import FoundraSpendQuota

set_option warningAsError true

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

/-! ### Footprint helpers -/

/-- One 8-byte write inside the 72-byte quota span changes nothing
outside the span. -/
theorem memEqOutside_writeU64_span72 {s : SvmState} {base a v off : UInt64}
    (hfits : base.toNat + 72 ≤ 2 ^ 64) (hoff : off.toNat ≤ 64)
    (ha : a = base + off) :
    memEqOutside (s.writeU64 a v).mem s.mem (inSpan base 72) := by
  intro x hx
  subst ha
  have hadd : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  apply mem_writeU64_outside_span
  · omega
  · intro hx8
    apply hx
    unfold inSpan at hx8 ⊢
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega

/-- `pubkeyCopy` into the authority field (offset 8) writes only inside
the 72-byte quota span, even if the source key overlaps the span: every
store lands at offset 8, 16, 24 or 32. -/
theorem pubkeyCopy_ok_memEqOutside {base src : Ptr} {state copied : SvmState}
    (hfits : base.toNat + 72 ≤ 2 ^ 64)
    (h : pubkeyCopy (base + authorityOffset) src state = .ok () copied) :
    memEqOutside copied.mem state.mem (inSpan base 72) := by
  unfold pubkeyCopy at h
  rw [bind_ok_iff] at h
  obtain ⟨w0, s1, hw0, h⟩ := h
  simp only [rawLoadU64_ok_iff] at hw0
  obtain ⟨-, rfl⟩ := hw0
  rw [bind_ok_iff] at h
  obtain ⟨u, s2, hstore, h⟩ := h
  cases u
  rw [rawStoreU64_ok_iff] at hstore
  subst hstore
  rw [bind_ok_iff] at h
  obtain ⟨w1, s3, hw1, h⟩ := h
  simp only [rawLoadU64_ok_iff] at hw1
  obtain ⟨-, rfl⟩ := hw1
  rw [bind_ok_iff] at h
  obtain ⟨u, s4, hstore, h⟩ := h
  cases u
  rw [rawStoreU64_ok_iff] at hstore
  subst hstore
  rw [bind_ok_iff] at h
  obtain ⟨w2, s5, hw2, h⟩ := h
  simp only [rawLoadU64_ok_iff] at hw2
  obtain ⟨-, rfl⟩ := hw2
  rw [bind_ok_iff] at h
  obtain ⟨u, s6, hstore, h⟩ := h
  cases u
  rw [rawStoreU64_ok_iff] at hstore
  subst hstore
  rw [bind_ok_iff] at h
  obtain ⟨w3, s7, hw3, h⟩ := h
  simp only [rawLoadU64_ok_iff] at hw3
  obtain ⟨-, rfl⟩ := hw3
  rw [rawStoreU64_ok_iff] at h
  subst h
  -- copied = four writes at base+8, base+16, base+24, base+32
  exact memEqOutside_trans
    (memEqOutside_writeU64_span72 hfits (off := 32) (by decide)
      (by rw [UInt64.add_assoc]; rfl))
    (memEqOutside_trans
      (memEqOutside_writeU64_span72 hfits (off := 24) (by decide)
        (by rw [UInt64.add_assoc]; rfl))
      (memEqOutside_trans
        (memEqOutside_writeU64_span72 hfits (off := 16) (by decide)
          (by rw [UInt64.add_assoc]; rfl))
        (memEqOutside_writeU64_span72 hfits (off := 8) (by decide) rfl)))

/-! ### Step characterizations (repo private lemmas, restated) -/

theorem reserveQuota_step (quota authority : AccountView)
    (sequence amount : UInt64) (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠
          readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset))
          (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64
            (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr =
      readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr =
        readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64,
        AccountView.writeDataU64, rawLoadU64, rawStoreU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset)
          authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state
          (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset))
        (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset))
        (state.readU64 (base + sequenceOffset)) sequence amount state =
        outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64,
        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset)
          authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state
          (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind,
      SolanaM.bind, SolanaM.require, SolanaM.fail, AccountView.dataPtr,
      initialized]

theorem initializeQuota_step (quota authority : AccountView)
    (budget perRequest : UInt64) (state : SvmState) :
    let base := AccountView.dataPtr quota
    initializeQuota quota authority budget perRequest state =
      if state.readU8 (quota + ABI.accIsSignerOffset) = 0 then
        .err Err.missingRequiredSignature state
      else if state.readU64 base ≠ 0 then
        .err Err.accountAlreadyInitialized state
      else if perRequest != 0 && perRequest <= budget then
        match pubkeyCopy (base + authorityOffset)
            (AccountView.keyPtr authority) state with
        | .ok _ copied =>
          let limits := (copied.writeU64 (base + budgetOffset) budget).writeU64
            (base + perRequestOffset) perRequest
          let counters := (limits.writeU64 (base + reservedOffset) 0).writeU64
            (base + sequenceOffset) 1
          .ok () (counters.writeU64 (base + 0) 1)
        | .err code next => .err code next
      else .err Err.invalidArgument state := by
  simp only [initializeQuota, AccountView.requireSigner,
    AccountView.isSigner, AccountView.readDataU64, AccountView.writeDataU64,
    AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64, Bind.bind,
    Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
    UInt64.add_assoc, UInt64.add_zero]
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [unsigned, SolanaM.fail]
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [unsigned, fresh, valid, SolanaM.pure]
      cases pubkeyCopy (quota + (ABI.accDataOffset + authorityOffset))
        (AccountView.keyPtr authority) state <;> rfl
    · simp [unsigned, fresh, valid, SolanaM.pure, SolanaM.fail]
  · simp [unsigned, fresh, SolanaM.pure, SolanaM.fail]

theorem reserve_err {budget cap reserved expected sequence amount code : UInt64}
    {state next : SvmState}
    (failed : reserve budget cap reserved expected sequence amount state =
      .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed

/-! ### Handler footprints -/

/-- A successful reserve writes only inside the quota's 72 data bytes
(it writes the reserved total at offset 56 and the sequence at 64). -/
theorem reserveQuota_ok_memEqOutside {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : reserveQuota quota authority sequence amount state =
      .ok () result) :
    memEqOutside result.mem state.mem
      (inSpan (AccountView.dataPtr quota) 72) := by
  have step := reserveQuota_step quota authority sequence amount state
  rw [step] at h
  split at h
  · cases h
  split at h
  · cases h
  cases outcome : reserve
      (state.readU64 (AccountView.dataPtr quota + budgetOffset))
      (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
      (state.readU64 (AccountView.dataPtr quota + reservedOffset))
      (state.readU64 (AccountView.dataPtr quota + sequenceOffset))
      sequence amount state with
  | err code next => rw [outcome] at h; cases h
  | ok values next =>
    rw [outcome] at h
    obtain ⟨total, following⟩ := values
    have hnext : state = next :=
      ((successfulReservation _ _ _ _ _ _ _ _ _ _ outcome).2.2.2.2.2.2.2).symm
    subst hnext
    have hresult : result =
        (state.writeU64 (AccountView.dataPtr quota + reservedOffset)
          total).writeU64
          (AccountView.dataPtr quota + sequenceOffset) following :=
      (SvmStep.ok.inj h).2.symm
    subst hresult
    exact memEqOutside_trans
      (memEqOutside_writeU64_span72 hfits (off := 64) (by decide) rfl)
      (memEqOutside_writeU64_span72 hfits (off := 56) (by decide) rfl)

/-- A successful initialize writes only inside the quota's 72 data bytes
(authority key at offset 8, then budget/cap/reserved/sequence/version). -/
theorem initializeQuota_ok_memEqOutside {quota authority : AccountView}
    {budget perRequest : UInt64} {state result : SvmState}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : initializeQuota quota authority budget perRequest state =
      .ok () result) :
    memEqOutside result.mem state.mem
      (inSpan (AccountView.dataPtr quota) 72) := by
  have step := initializeQuota_step quota authority budget perRequest state
  rw [step] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases hcopy : pubkeyCopy
        (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority) state with
    | err code next => rw [hcopy] at h; cases h
    | ok u copied =>
      rw [hcopy] at h
      have hresult : result =
          ((((copied.writeU64 (AccountView.dataPtr quota + budgetOffset)
              budget).writeU64
              (AccountView.dataPtr quota + perRequestOffset)
              perRequest).writeU64
              (AccountView.dataPtr quota + reservedOffset) 0).writeU64
              (AccountView.dataPtr quota + sequenceOffset) 1).writeU64
              (AccountView.dataPtr quota + 0) 1 :=
        (SvmStep.ok.inj h).2.symm
      subst hresult
      exact memEqOutside_trans
        (memEqOutside_writeU64_span72 hfits (off := 0) (by decide) rfl)
        (memEqOutside_trans
          (memEqOutside_writeU64_span72 hfits (off := 64) (by decide) rfl)
          (memEqOutside_trans
            (memEqOutside_writeU64_span72 hfits (off := 56) (by decide) rfl)
            (memEqOutside_trans
              (memEqOutside_writeU64_span72 hfits (off := 48) (by decide) rfl)
              (memEqOutside_trans
                (memEqOutside_writeU64_span72 hfits (off := 40) (by decide)
                  rfl)
                (pubkeyCopy_ok_memEqOutside hfits hcopy)))))
  · cases h

/-- Reserve footprint from a successful `runEntry`. -/
theorem reserveQuota_runEntry_memEqOutside {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : SolanaM.runEntry (reserveQuota quota authority sequence amount)
      state = (0, result)) :
    memEqOutside result.mem state.mem
      (inSpan (AccountView.dataPtr quota) 72) := by
  apply reserveQuota_ok_memEqOutside (authority := authority)
    (sequence := sequence) (amount := amount) hfits
  have step := reserveQuota_step quota authority sequence amount state
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state
        (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · rw [SolanaM.runEntry, step] at h
      simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at h
      rw [step]
      simp only [initialized, key, ne_self_iff_false, ↓reduceIte]
      cases outcome : reserve
          (state.readU64 (AccountView.dataPtr quota + budgetOffset))
          (state.readU64 (AccountView.dataPtr quota + perRequestOffset))
          (state.readU64 (AccountView.dataPtr quota + reservedOffset))
          (state.readU64 (AccountView.dataPtr quota + sequenceOffset))
          sequence amount state with
      | err code next =>
        rw [outcome] at h
        simp only [Prod.mk.injEq] at h
        exact absurd h.1 (reserve_err outcome).1
      | ok values next =>
        rw [outcome] at h
        simp only [Prod.mk.injEq, true_and] at h
        dsimp only
        rw [← h]
    · rw [SolanaM.runEntry, step] at h
      simp [initialized, key, Err.incorrectProgramId] at h
  · rw [SolanaM.runEntry, step] at h
    simp [initialized, Err.uninitializedAccount] at h

/-! ### Entrypoint footprint -/

/-- `Input.parse2` never changes the state (the repo's private
`parse2_preserves`, restated). -/
theorem parse2_preserves_state {input : Ptr} {state next : SvmState}
    {parsed : AccountView × AccountView × LeanSVM.ByteSlice × Ptr}
    (h : Input.parse2 input state = .ok parsed next) : next = state := by
  unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    SolanaM.fail] at h
  by_cases hn : state.readU64 input ≥ 2
  · simp only [hn, decide_true, ↓reduceIte, SolanaM.pure,
      AccountView.nextCursor_exact] at h
    cases hsk : Input.skipAccounts _ _ state with
    | err _ _ => rw [hsk] at h; cases h
    | ok _ s1 =>
      rw [hsk] at h; cases h
      exact Input.skipAccounts_preserves_state _ _ _ _ _ hsk
  · simp [hn, SolanaM.fail] at h

/-- The title, existential form: a successful instruction writes only
the first account's 72 data bytes, whichever operation it was. -/
theorem entrypoint_ok_exists_memEqOutside {input : Ptr}
    {state result : SvmState}
    (h : entrypoint input state = .ok () result) :
    ∃ (quota authority : AccountView) (ix : LeanSVM.ByteSlice)
      (programId : Ptr),
      Input.parse2 input state = .ok (quota, authority, ix, programId) state ∧
      ((AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64 →
        memEqOutside result.mem state.mem
          (inSpan (AccountView.dataPtr quota) 72)) := by
  unfold entrypoint at h
  rw [bind_ok_iff] at h
  obtain ⟨count, s1, hcount, h⟩ := h
  simp only [Input.numAccounts, rawLoadU64_ok_iff] at hcount
  obtain ⟨-, hs⟩ := hcount
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s2, hreq, h⟩ := h
  cases u
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs⟩ := hreq
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨parsed, s3, hparsed, h⟩ := h
  have hs3 : s3 = state := parse2_preserves_state hparsed
  rw [hs3] at h hparsed
  obtain ⟨quota, authority, ix, programId⟩ := parsed
  refine ⟨quota, authority, ix, programId, hparsed, ?_⟩
  intro hfits
  rw [bind_ok_iff] at h
  obtain ⟨u, s4, hlen, h⟩ := h
  cases u
  rw [require_ok_iff] at hlen
  obtain ⟨-, hs⟩ := hlen
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s5, hnd1, h⟩ := h
  cases u
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff quota Err.invalidAccountData
    state s5).mp hnd1
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s6, hnd2, h⟩ := h
  cases u
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff authority Err.invalidAccountData
    state s6).mp hnd2
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s7, hw, h⟩ := h
  cases u
  obtain ⟨-, hs⟩ := (requireWritable_ok_iff quota Err.invalidAccountData
    state s7).mp hw
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s8, hsign, h⟩ := h
  cases u
  obtain ⟨-, hs⟩ := (requireSigner_ok_iff authority
    Err.missingRequiredSignature state s8).mp hsign
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s9, howner, h⟩ := h
  cases u
  rw [requireKeyEq_ok_iff] at howner
  obtain ⟨-, hs⟩ := howner
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨size, s10, hsize, h⟩ := h
  simp only [AccountView.dataLen, rawLoadU64_ok_iff] at hsize
  obtain ⟨-, hs⟩ := hsize
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s11, hquota, h⟩ := h
  cases u
  rw [require_ok_iff] at hquota
  obtain ⟨-, hs⟩ := hquota
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨operation, s12, hoperation, h⟩ := h
  simp only [loadU64_ok_iff] at hoperation
  obtain ⟨-, hs⟩ := hoperation
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨first, s13, hfirst, h⟩ := h
  simp only [loadU64_ok_iff] at hfirst
  obtain ⟨-, hs⟩ := hfirst
  rw [hs] at h
  rw [bind_ok_iff] at h
  obtain ⟨second, s14, hsecond, h⟩ := h
  simp only [loadU64_ok_iff] at hsecond
  obtain ⟨-, hs⟩ := hsecond
  rw [hs] at h
  by_cases hop1 : operation = 1
  · subst hop1
    simp only [show ((1 : UInt64) == 1) = true by decide, ↓reduceIte] at h
    exact initializeQuota_ok_memEqOutside hfits h
  by_cases hop2 : operation = 2
  · subst hop2
    simp only [show ((2 : UInt64) == 1) = false by decide,
      show ((2 : UInt64) == 2) = true by decide, ↓reduceIte] at h
    exact reserveQuota_ok_memEqOutside hfits h
  · have hne1 : (operation == 1) = false := beq_false_of_ne hop1
    have hne2 : (operation == 2) = false := beq_false_of_ne hop2
    simp [hne1, hne2, SolanaM.fail] at h

/-- The title with the quota account named by a parse hypothesis. -/
theorem entrypoint_ok_memEqOutside {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : entrypoint input state = .ok () result) :
    memEqOutside result.mem state.mem
      (inSpan (AccountView.dataPtr quota) 72) := by
  obtain ⟨quota', authority', ix', programId', hparsed, hfoot⟩ :=
    entrypoint_ok_exists_memEqOutside h
  rw [hparse] at hparsed
  obtain ⟨hquota, -⟩ := SvmStep.ok.inj hparsed
  obtain ⟨rfl, -, -, -⟩ := Prod.mk.inj hquota
  exact hfoot hfits

/-! ### Other spellings of the footprint -/

/-- Byte-wise form. -/
theorem entrypoint_ok_readU8_outside {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : entrypoint input state = .ok () result)
    {x : UInt64} (hx : ¬ inSpan (AccountView.dataPtr quota) 72 x) :
    result.readU8 x = state.readU8 x :=
  entrypoint_ok_memEqOutside hparse hfits h x hx

/-- Nat-address form: every byte below the data span or at/after its end
is unchanged. -/
theorem entrypoint_ok_mem_outside_nat {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : entrypoint input state = .ok () result)
    {x : UInt64}
    (hx : x.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ x.toNat) :
    result.mem x = state.mem x := by
  apply entrypoint_ok_memEqOutside hparse hfits h
  unfold inSpan
  have h72 : (72 : UInt64).toNat = 72 := rfl
  omega

/-- `inSpanNat` and `quotaSize` spellings. -/
theorem entrypoint_ok_memEqOutside_inSpanNat {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hfits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (h : entrypoint input state = .ok () result) :
    memEqOutside result.mem state.mem
      (inSpanNat (AccountView.dataPtr quota) 72) ∧
    memEqOutside result.mem state.mem
      (inSpan (AccountView.dataPtr quota) quotaSize) :=
  ⟨entrypoint_ok_memEqOutside hparse hfits h,
   entrypoint_ok_memEqOutside hparse hfits h⟩


/-! ### Error codes are nonzero (for the `runEntry` form) -/

/-- Every error this computation can return has a nonzero code. -/
def ErrNonZero {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (code : UInt64) (s' : SvmState),
    m s = .err code s' → code ≠ 0

theorem ErrNonZero.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNonZero m) (hf : ∀ a, ErrNonZero (f a)) :
    ErrNonZero (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm s code s' hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 code s' h

theorem ErrNonZero.pure {α : Type} (a : α) :
    ErrNonZero (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

theorem ErrNonZero.solanaPure {α : Type} (a : α) :
    ErrNonZero (SolanaM.pure a) := by
  intro s code s' h
  cases h

theorem ErrNonZero.fail {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    ErrNonZero (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hcode

theorem ErrNonZero.require (cond : Bool) {code : UInt64}
    (hcode : code ≠ 0) : ErrNonZero (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond <;> cases h
  exact hcode

theorem ErrNonZero.ite {α : Type} (c : Prop) [Decidable c]
    {t e : SolanaM α} (ht : ErrNonZero t) (he : ErrNonZero e) :
    ErrNonZero (if c then t else e) := by
  intro s code s' h
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    exact ht s code s' h
  · simp only [hc, ↓reduceIte] at h
    exact he s code s' h

theorem ErrNonZero.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : ErrNonZero t) (he : ErrNonZero e) :
    ErrNonZero (if b then t else e) :=
  ErrNonZero.ite (b = true) ht he

theorem errNonZero_rawLoadU8 (ptr : Ptr) : ErrNonZero (rawLoadU8 ptr) := by
  intro s code s' h
  cases h

theorem errNonZero_rawLoadU64 (ptr : Ptr) : ErrNonZero (rawLoadU64 ptr) := by
  intro s code s' h
  cases h

theorem errNonZero_rawStoreU64 (ptr : Ptr) (v : UInt64) :
    ErrNonZero (rawStoreU64 ptr v) := by
  intro s code s' h
  cases h

theorem errNonZero_loadU64 (ptr : Ptr) (off : UInt64) :
    ErrNonZero (loadU64 ptr off) :=
  errNonZero_rawLoadU64 _

theorem errNonZero_numAccounts (input : Ptr) :
    ErrNonZero (Input.numAccounts input) :=
  errNonZero_rawLoadU64 _

theorem errNonZero_dataLen (acc : AccountView) :
    ErrNonZero (AccountView.dataLen acc) :=
  errNonZero_rawLoadU64 _

theorem errNonZero_readDataU64 (acc : AccountView) (off : UInt64) :
    ErrNonZero (AccountView.readDataU64 acc off) :=
  errNonZero_rawLoadU64 _

theorem errNonZero_writeDataU64 (acc : AccountView) (off v : UInt64) :
    ErrNonZero (AccountView.writeDataU64 acc off v) :=
  errNonZero_rawStoreU64 _ _

theorem errNonZero_isSigner (acc : AccountView) :
    ErrNonZero (AccountView.isSigner acc) :=
  ErrNonZero.bind (errNonZero_rawLoadU8 _) fun _ => ErrNonZero.pure _

theorem errNonZero_isWritable (acc : AccountView) :
    ErrNonZero (AccountView.isWritable acc) :=
  ErrNonZero.bind (errNonZero_rawLoadU8 _) fun _ => ErrNonZero.pure _

theorem errNonZero_requireSigner (acc : AccountView) :
    ErrNonZero (AccountView.requireSigner acc) :=
  ErrNonZero.bind (errNonZero_isSigner acc) fun _ =>
    ErrNonZero.require _ (by decide)

theorem errNonZero_requireWritable (acc : AccountView) :
    ErrNonZero (AccountView.requireWritable acc) :=
  ErrNonZero.bind (errNonZero_isWritable acc) fun _ =>
    ErrNonZero.require _ (by decide)

theorem errNonZero_requireNonDup (acc : AccountView) :
    ErrNonZero (AccountView.requireNonDup acc) :=
  ErrNonZero.bind (errNonZero_rawLoadU8 _) fun _ =>
    ErrNonZero.require _ (by decide)

theorem errNonZero_pubkeyEq (p1 p2 : Ptr) : ErrNonZero (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.cond _ (ErrNonZero.pure _) ?_
  refine ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.cond _ (ErrNonZero.pure _) ?_
  refine ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.cond _ (ErrNonZero.pure _) ?_
  exact ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ => ErrNonZero.pure _

theorem errNonZero_requireKeyEq (p1 p2 : Ptr) (err : UInt64)
    (herr : err ≠ 0) : ErrNonZero (requireKeyEq p1 p2 err) :=
  ErrNonZero.bind (errNonZero_pubkeyEq p1 p2) fun _ =>
    ErrNonZero.require _ herr

theorem errNonZero_pubkeyCopy (dst src : Ptr) :
    ErrNonZero (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  exact ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawStoreU64 _ _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawStoreU64 _ _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    ErrNonZero.bind (errNonZero_rawStoreU64 _ _) fun _ =>
    ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
    errNonZero_rawStoreU64 _ _

theorem errNonZero_nextCursor (acc : AccountView) :
    ErrNonZero (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  exact ErrNonZero.bind (errNonZero_rawLoadU8 _) fun _ =>
    ErrNonZero.cond _
      (ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
        ErrNonZero.pure _)
      (ErrNonZero.pure _)

theorem errNonZero_skipAccounts (cursor : Ptr) (rem : UInt64) :
    ErrNonZero (Input.skipAccounts cursor rem) := by
  suffices ∀ (n : Nat) (r : UInt64) (c : Ptr), r.toNat = n →
      ErrNonZero (Input.skipAccounts c r) from
    this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact ErrNonZero.pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _
        (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    exact ErrNonZero.bind (errNonZero_nextCursor c) fun nxt =>
      ih (r - 1) nxt hrsub

theorem errNonZero_parse2 (input : Ptr) :
    ErrNonZero (Input.parse2 input) :=
  ErrNonZero.bind (errNonZero_numAccounts input) fun _ =>
  ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
  ErrNonZero.bind (errNonZero_nextCursor _) fun _ =>
  ErrNonZero.bind (errNonZero_nextCursor _) fun _ =>
  ErrNonZero.bind (errNonZero_skipAccounts _ _) fun _ =>
  ErrNonZero.bind (errNonZero_rawLoadU64 _) fun _ =>
  ErrNonZero.pure _

theorem errNonZero_reserve (budget cap reserved expected sequence amount :
    UInt64) :
    ErrNonZero (reserve budget cap reserved expected sequence amount) := by
  intro s code s' h
  exact (reserve_err h).1

theorem errNonZero_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNonZero (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  exact ErrNonZero.bind (errNonZero_requireSigner quota) fun _ =>
    ErrNonZero.bind (errNonZero_readDataU64 quota 0) fun _ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_pubkeyCopy _ _) fun _ =>
    ErrNonZero.bind (errNonZero_writeDataU64 quota budgetOffset budget)
      fun _ =>
    ErrNonZero.bind (errNonZero_writeDataU64 quota perRequestOffset
      perRequest) fun _ =>
    ErrNonZero.bind (errNonZero_writeDataU64 quota reservedOffset 0)
      fun _ =>
    ErrNonZero.bind (errNonZero_writeDataU64 quota sequenceOffset 1)
      fun _ =>
    errNonZero_writeDataU64 quota 0 1

theorem errNonZero_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNonZero (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  exact ErrNonZero.bind (errNonZero_readDataU64 quota 0) fun _ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_requireKeyEq _ _ _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_readDataU64 quota budgetOffset) fun _ =>
    ErrNonZero.bind (errNonZero_readDataU64 quota perRequestOffset)
      fun _ =>
    ErrNonZero.bind (errNonZero_readDataU64 quota reservedOffset) fun _ =>
    ErrNonZero.bind (errNonZero_readDataU64 quota sequenceOffset) fun _ =>
    ErrNonZero.bind (errNonZero_reserve _ _ _ _ _ _) fun values =>
    ErrNonZero.bind (errNonZero_writeDataU64 quota reservedOffset
      values.1) fun _ =>
    errNonZero_writeDataU64 quota sequenceOffset values.2

theorem errNonZero_entrypoint (input : Ptr) :
    ErrNonZero (entrypoint input) := by
  unfold entrypoint
  refine ErrNonZero.bind (errNonZero_numAccounts input) fun _ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_parse2 input)
      fun ⟨quota, authority, ix, programId⟩ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_requireNonDup quota) fun _ =>
    ErrNonZero.bind (errNonZero_requireNonDup authority) fun _ =>
    ErrNonZero.bind (errNonZero_requireWritable quota) fun _ =>
    ErrNonZero.bind (errNonZero_requireSigner authority) fun _ =>
    ErrNonZero.bind (errNonZero_requireKeyEq _ _ _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_dataLen quota) fun _ =>
    ErrNonZero.bind (ErrNonZero.require _ (by decide)) fun _ =>
    ErrNonZero.bind (errNonZero_loadU64 ix.ptr 0) fun operation =>
    ErrNonZero.bind (errNonZero_loadU64 ix.ptr 8) fun first =>
    ErrNonZero.bind (errNonZero_loadU64 ix.ptr 16) fun second => ?_
  exact ErrNonZero.cond _
    (errNonZero_initializeQuota quota authority first second)
    (ErrNonZero.cond _
      (errNonZero_reserveQuota quota authority first second)
      (ErrNonZero.fail (by decide)))

/-- The quota account returned by `Input.parse2` is the first account. -/
theorem parse2_fst {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state : SvmState}
    (h : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state) :
    quota = Input.firstAccount input := by
  unfold Input.parse2 Input.numAccounts rawLoadU64 SolanaM.require at h
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
    SolanaM.fail] at h
  by_cases hn : state.readU64 input ≥ 2
  · simp only [hn, decide_true, ↓reduceIte, SolanaM.pure,
      AccountView.nextCursor_exact] at h
    cases hsk : Input.skipAccounts _ _ state with
    | err _ _ => rw [hsk] at h; cases h
    | ok _ s1 => rw [hsk] at h; cases h; rfl
  · simp [hn, SolanaM.fail] at h

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  cases hstep : entrypoint input state with
  | err code errState =>
    have hcode := Foundra.SpendQuota.errNonZero_entrypoint input state code
      errState hstep
    rw [SolanaM.runEntry, hstep] at accepted
    simp only [Prod.mk.injEq] at accepted
    exact absurd accepted.1 hcode
  | ok u okState =>
    cases u
    rw [SolanaM.runEntry, hstep] at accepted
    simp only [Prod.mk.injEq, true_and] at accepted
    subst accepted
    obtain ⟨quota, authority, ix, programId, hparse, hfoot⟩ :=
      Foundra.SpendQuota.entrypoint_ok_exists_memEqOutside hstep
    have hquota : quota = Input.firstAccount input :=
      Foundra.SpendQuota.parse2_fst hparse
    subst hquota
    have hmem := hfoot fits
    show okState.mem addr = state.mem addr
    apply hmem
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    omega
