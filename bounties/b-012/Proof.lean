import FoundraSpendQuota

set_option warningAsError true

/-!
Pre-work candidate lemmas for Lean Directory bounty b-012
(foundra-spend-quota, Tier S, statement not yet published).

Title: "A successful reserve was signed by the quota's stored authority".

Assumptions (adapt when the statement appears):
* Names and signatures are as in the cloned repo at commit
  c71ec1b902d789930ebfd41221297d105c2e3f6b, single file
  `FoundraSpendQuota.lean`, namespace `Foundra.SpendQuota`, toolchain
  v4.36.0, depending on lean-svm (rev b76768fa32c62ffe2e8287149e5814f7fe3cf041).
* "Successful reserve" is covered at three levels: the `reserveQuota`
  handler returning `.ok`, the same via `SolanaM.runEntry = (0, result)`,
  and the full `entrypoint` with an `Input.parse2` hypothesis identifying
  the quota/authority accounts and operation 2 in the instruction data.
  The signer half of the title only exists at entrypoint level
  (`reserveQuota` itself checks the stored key but not the signature;
  `entrypoint` runs `AccountView.requireSigner authority` first), so the
  handler-level lemmas conclude the stored-authority key equality (plus
  the initialized version), and the entrypoint lemmas conclude
  signer-flag-nonzero plus that equality.
* The stored authority is `readPubkey state (AccountView.dataPtr quota +
  authorityOffset)` (`authorityOffset = 8`); the signing account's key is
  `readPubkey state (AccountView.keyPtr authority)`.  Word-wise and
  `decide` forms, and contrapositives (wrong key / unsigned authority
  cannot reserve), are included.
* `reserveQuota_step` below is the repo's private `reserveQuotaStep`
  restated, since a candidate outside the file cannot use a private
  lemma.  If the final theorem lands inside `FoundraSpendQuota.lean`,
  delete the copy and use the repo's lemma directly.
-/

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

/-- Step characterization of `reserveQuota` (the repo's private
`reserveQuotaStep`, restated for use outside the file). -/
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

/-- Handler level: a successful `reserveQuota` ran on an initialized
quota and was called with the authority account whose key is the quota's
stored authority. -/
theorem reserveQuota_ok_storedAuthority {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (h : reserveQuota quota authority sequence amount state = .ok () result) :
    state.readU64 (AccountView.dataPtr quota) = 1 ∧
      readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have step := reserveQuota_step quota authority sequence amount state
  rw [step] at h
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state
        (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact ⟨initialized, key⟩
    · simp [initialized, key] at h
  · simp [initialized] at h

/-- Same conclusion from a successful `runEntry`. -/
theorem reserveQuota_runEntry_storedAuthority {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (h : SolanaM.runEntry (reserveQuota quota authority sequence amount)
      state = (0, result)) :
    state.readU64 (AccountView.dataPtr quota) = 1 ∧
      readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have step := reserveQuota_step quota authority sequence amount state
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state
        (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact ⟨initialized, key⟩
    · rw [SolanaM.runEntry, step] at h
      simp [initialized, key, Err.incorrectProgramId] at h
  · rw [SolanaM.runEntry, step] at h
    simp [initialized, Err.uninitializedAccount] at h

/-- Word-wise form of the stored-authority equality. -/
theorem reserveQuota_ok_storedAuthority_words {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (h : reserveQuota quota authority sequence amount state = .ok () result) :
    state.readU64 (AccountView.dataPtr quota + authorityOffset) =
        state.readU64 (AccountView.keyPtr authority) ∧
      state.readU64 (AccountView.dataPtr quota + authorityOffset + 8) =
        state.readU64 (AccountView.keyPtr authority + 8) ∧
      state.readU64 (AccountView.dataPtr quota + authorityOffset + 16) =
        state.readU64 (AccountView.keyPtr authority + 16) ∧
      state.readU64 (AccountView.dataPtr quota + authorityOffset + 24) =
        state.readU64 (AccountView.keyPtr authority + 24) := by
  have key := (reserveQuota_ok_storedAuthority h).2
  unfold readPubkey at key
  injection key with h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- `decide` form of the stored-authority equality. -/
theorem reserveQuota_ok_storedAuthority_decide {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (h : reserveQuota quota authority sequence amount state = .ok () result) :
    decide (readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority)) = true :=
  decide_eq_true_eq.mpr (reserveQuota_ok_storedAuthority h).2

/-- Handler success plus a signer flag is the title in one conjunction. -/
theorem reserveQuota_ok_signedByStoredAuthority {quota authority : AccountView}
    {sequence amount : UInt64} {state result : SvmState}
    (signed : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0)
    (h : reserveQuota quota authority sequence amount state = .ok () result) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) :=
  ⟨signed, (reserveQuota_ok_storedAuthority h).2⟩

/-- Contrapositive, handler level: on an initialized quota, an authority
account whose key is not the stored authority is rejected with
`Err.incorrectProgramId` and no state change. -/
theorem reserveQuota_wrongAuthority_rejected {quota authority : AccountView}
    {sequence amount : UInt64} {state : SvmState}
    (initialized : state.readU64 (AccountView.dataPtr quota) = 1)
    (wrong : readPubkey state (AccountView.dataPtr quota + authorityOffset) ≠
      readPubkey state (AccountView.keyPtr authority)) :
    reserveQuota quota authority sequence amount state =
      .err Err.incorrectProgramId state := by
  have step := reserveQuota_step quota authority sequence amount state
  rw [step]
  simp [initialized, wrong]

theorem reserveQuota_wrongAuthority_runEntry {quota authority : AccountView}
    {sequence amount : UInt64} {state : SvmState}
    (initialized : state.readU64 (AccountView.dataPtr quota) = 1)
    (wrong : readPubkey state (AccountView.dataPtr quota + authorityOffset) ≠
      readPubkey state (AccountView.keyPtr authority)) :
    let (code, after) := SolanaM.runEntry
      (reserveQuota quota authority sequence amount) state
    code ≠ 0 ∧ after = state := by
  rw [SolanaM.runEntry,
    reserveQuota_wrongAuthority_rejected initialized wrong]
  simp [Err.incorrectProgramId]

/-! ### Entrypoint level: the signer half of the title -/

/-- A successful reserve instruction (operation 2) through the full
entrypoint was signed by the quota's stored authority: the authority
account's signer flag is set and its key equals the stored authority. -/
theorem entrypoint_reserve_signedByStoredAuthority
    {input quota authority : Ptr} {ix : LeanSVM.ByteSlice}
    {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hop : state.readU64 ix.ptr = 2)
    (h : entrypoint input state = .ok () result) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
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
  rw [hparse] at hparsed
  obtain ⟨rfl, hs⟩ := SvmStep.ok.inj hparsed
  rw [← hs] at h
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
  obtain ⟨signed, hs⟩ := (requireSigner_ok_iff authority
    Err.missingRequiredSignature state s8).mp hsign
  rw [hs] at h
  refine ⟨signed, ?_⟩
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
  obtain ⟨hoperation, hs⟩ := hoperation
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
  have hoperation2 : operation = 2 := by
    rw [hoperation]
    simpa using hop
  rw [hoperation2] at h
  simp only [show ((2 : UInt64) == 1) = false by decide,
    show ((2 : UInt64) == 2) = true by decide, ↓reduceIte] at h
  exact (reserveQuota_ok_storedAuthority h).2

/-- Bool/`decide` form of the entrypoint conclusion. -/
theorem entrypoint_reserve_signedByStoredAuthority_bool
    {input quota authority : Ptr} {ix : LeanSVM.ByteSlice}
    {programId : Ptr} {state result : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hop : state.readU64 ix.ptr = 2)
    (h : entrypoint input state = .ok () result) :
    (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true ∧
      decide (readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)) = true := by
  obtain ⟨signed, key⟩ :=
    entrypoint_reserve_signedByStoredAuthority hparse hop h
  exact ⟨bne_iff_ne.mpr signed, decide_eq_true_eq.mpr key⟩

/-- Contrapositive, entrypoint level: an unsigned authority account
cannot successfully reserve, whatever else the instruction contains. -/
theorem entrypoint_reserve_unsigned_rejected
    {input quota authority : Ptr} {ix : LeanSVM.ByteSlice}
    {programId : Ptr} {state : SvmState}
    (hparse : Input.parse2 input state =
      .ok (quota, authority, ix, programId) state)
    (hop : state.readU64 ix.ptr = 2)
    (unsigned : state.readU8 (authority + ABI.accIsSignerOffset) = 0) :
    ∀ result : SvmState, entrypoint input state ≠ .ok () result := by
  intro result h
  exact (entrypoint_reserve_signedByStoredAuthority hparse hop h).1 unsigned

end Foundra.SpendQuota

open Foundra.SpendQuota

/-! ### Every error code reachable from the entrypoint is nonzero

This turns a successful `SolanaM.runEntry` (exit code 0) into an
`.ok` result, which the candidate lemmas above can peel. -/

/-- All error codes a computation can return are nonzero. -/
def ErrNonzero {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (c : UInt64) (s' : SvmState), m s = .err c s' → c ≠ 0

theorem ErrNonzero.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : ErrNonzero m) (hf : ∀ a, ErrNonzero (f a)) :
    ErrNonzero (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm' : m s with
  | err c0 s0 =>
    simp only [hm'] at h
    obtain ⟨rfl, rfl⟩ := SvmStep.err.inj h
    exact hm s c0 s0 hm'
  | ok a s1 =>
    simp only [hm'] at h
    exact hf a s1 c s' h

theorem errNonzero_pure {α : Type} (a : α) :
    ErrNonzero (Pure.pure a : SolanaM α) := by
  intro s c s' h
  change SvmStep.ok a s = .err c s' at h
  cases h

theorem errNonzero_solanaPure {α : Type} (a : α) :
    ErrNonzero (SolanaM.pure a : SolanaM α) := by
  intro s c s' h
  change SvmStep.ok a s = .err c s' at h
  cases h

theorem errNonzero_fail {α : Type} {c : UInt64} (hc : c ≠ 0) :
    ErrNonzero (SolanaM.fail c : SolanaM α) := by
  intro s c' s' h
  change SvmStep.err c s = .err c' s' at h
  obtain ⟨rfl, -⟩ := SvmStep.err.inj h
  exact hc

theorem errNonzero_require {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
    ErrNonzero (SolanaM.require cond code) := by
  intro s c s' h
  unfold SolanaM.require at h
  cases cond with
  | true => simp [SolanaM.pure] at h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    obtain ⟨rfl, -⟩ := SvmStep.err.inj h
    exact hc

theorem errNonzero_rawLoadU8 (p : Ptr) : ErrNonzero (rawLoadU8 p) := by
  intro s c s' h
  unfold rawLoadU8 at h
  cases h

theorem errNonzero_rawLoadU64 (p : Ptr) : ErrNonzero (rawLoadU64 p) := by
  intro s c s' h
  unfold rawLoadU64 at h
  cases h

theorem errNonzero_rawStoreU64 (p : Ptr) (v : UInt64) :
    ErrNonzero (rawStoreU64 p v) := by
  intro s c s' h
  unfold rawStoreU64 at h
  cases h

theorem errNonzero_loadU64 (p off : Ptr) : ErrNonzero (loadU64 p off) :=
  errNonzero_rawLoadU64 (p + off)

theorem errNonzero_nextCursor (acc : AccountView) :
    ErrNonzero (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine ErrNonzero.bind (errNonzero_rawLoadU8 acc) fun dup => ?_
  by_cases h : (dup == ABI.nonDupMarker) = true
  · rw [ite_eq_left h]
    refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
    exact errNonzero_pure _
  · rw [ite_eq_right h]
    exact errNonzero_pure _

theorem errNonzero_skipAccounts (cursor : Ptr) (remaining : UInt64) :
    ErrNonzero (Input.skipAccounts cursor remaining) := by
  refine Input.skipAccounts.induct
    (fun cursor remaining => ErrNonzero (Input.skipAccounts cursor remaining))
    ?_ ?_ cursor remaining
  · intro cursor
    rw [Input.skipAccounts.eq_def, dite_eq_left rfl]
    exact errNonzero_pure _
  · intro cursor remaining hne ih
    rw [Input.skipAccounts.eq_def, dite_eq_right hne]
    exact ErrNonzero.bind (errNonzero_nextCursor cursor) ih

theorem errNonzero_parse2 (input : Ptr) : ErrNonzero (Input.parse2 input) := by
  unfold Input.parse2
  refine ErrNonzero.bind (errNonzero_rawLoadU64 input) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  dsimp only
  refine ErrNonzero.bind (errNonzero_nextCursor _) fun acc1 => ?_
  refine ErrNonzero.bind (errNonzero_nextCursor acc1) fun after1 => ?_
  refine ErrNonzero.bind (errNonzero_skipAccounts after1 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  exact errNonzero_pure _

theorem errNonzero_pubkeyEq (p1 p2 : Ptr) : ErrNonzero (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine ErrNonzero.bind (errNonzero_rawLoadU64 p1) fun a0 => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 p2) fun b0 => ?_
  by_cases h : (a0 != b0) = true
  · rw [ite_eq_left h]
    exact errNonzero_pure _
  · rw [ite_eq_right h]
    refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun a1 => ?_
    refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun b1 => ?_
    by_cases h : (a1 != b1) = true
    · rw [ite_eq_left h]
      exact errNonzero_pure _
    · rw [ite_eq_right h]
      refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun a2 => ?_
      refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun b2 => ?_
      by_cases h : (a2 != b2) = true
      · rw [ite_eq_left h]
        exact errNonzero_pure _
      · rw [ite_eq_right h]
        refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun a3 => ?_
        refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun b3 => ?_
        exact errNonzero_pure _

theorem errNonzero_requireKeyEq (p1 p2 : Ptr) {err : UInt64} (herr : err ≠ 0) :
    ErrNonzero (requireKeyEq p1 p2 err) := by
  unfold requireKeyEq
  refine ErrNonzero.bind (errNonzero_pubkeyEq p1 p2) fun _ => ?_
  exact errNonzero_require herr

theorem errNonzero_requireSigner (acc : AccountView) {err : UInt64}
    (herr : err ≠ 0) : ErrNonzero (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner AccountView.isSigner
  refine ErrNonzero.bind
    (ErrNonzero.bind (errNonzero_rawLoadU8 _) fun _ => errNonzero_pure _) fun _ => ?_
  exact errNonzero_require herr

theorem errNonzero_requireWritable (acc : AccountView) {err : UInt64}
    (herr : err ≠ 0) : ErrNonzero (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable AccountView.isWritable
  refine ErrNonzero.bind
    (ErrNonzero.bind (errNonzero_rawLoadU8 _) fun _ => errNonzero_pure _) fun _ => ?_
  exact errNonzero_require herr

theorem errNonzero_requireNonDup (acc : AccountView) {err : UInt64}
    (herr : err ≠ 0) : ErrNonzero (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  refine ErrNonzero.bind (errNonzero_rawLoadU8 acc) fun _ => ?_
  exact errNonzero_require herr

theorem errNonzero_pubkeyCopy (dst src : Ptr) : ErrNonzero (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine ErrNonzero.bind (errNonzero_rawLoadU64 src) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 dst _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  exact errNonzero_rawStoreU64 _ _

theorem errNonzero_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    ErrNonzero (reserve budget perRequest reserved expected sequence amount) := by
  show ErrNonzero
    (if sequence ≠ expected then SolanaM.fail unexpectedSequence
     else if amount = 0 ∨ perRequest < amount then SolanaM.fail invalidAmount
     else if reserved + amount < reserved ∨ expected + 1 ≤ expected then
       SolanaM.fail Err.arithmeticOverflow
     else if budget < reserved + amount then SolanaM.fail budgetExceeded
     else SolanaM.pure (reserved + amount, expected + 1))
  split
  · exact errNonzero_fail (by decide)
  split
  · exact errNonzero_fail (by decide)
  split
  · exact errNonzero_fail (by decide)
  split
  · exact errNonzero_fail (by decide)
  · exact errNonzero_solanaPure _

theorem errNonzero_initializeQuota (quota authority : AccountView)
    (budget perRequest : UInt64) :
    ErrNonzero (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine ErrNonzero.bind (errNonzero_requireSigner quota (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_pubkeyCopy _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ _) fun _ => ?_
  exact errNonzero_rawStoreU64 _ _

theorem errNonzero_reserveQuota (quota authority : AccountView)
    (sequence amount : UInt64) :
    ErrNonzero (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun budget => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun perRequest => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun reserved => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun expected => ?_
  refine ErrNonzero.bind (errNonzero_reserve budget perRequest reserved expected
    sequence amount) fun ⟨total, following⟩ => ?_
  refine ErrNonzero.bind (errNonzero_rawStoreU64 _ total) fun _ => ?_
  exact errNonzero_rawStoreU64 _ following

theorem errNonzero_entrypoint (input : Ptr) : ErrNonzero (entrypoint input) := by
  unfold entrypoint
  refine ErrNonzero.bind (errNonzero_rawLoadU64 input) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_parse2 input)
    fun ⟨quota, authority, ix, programId⟩ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireNonDup quota (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireNonDup authority (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireWritable quota (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireSigner authority (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_requireKeyEq _ _ (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_rawLoadU64 _) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_require (by decide)) fun _ => ?_
  refine ErrNonzero.bind (errNonzero_loadU64 ix.ptr 0) fun operation => ?_
  refine ErrNonzero.bind (errNonzero_loadU64 ix.ptr 8) fun first => ?_
  refine ErrNonzero.bind (errNonzero_loadU64 ix.ptr 16) fun second => ?_
  by_cases h1 : (operation == 1) = true
  · rw [ite_eq_left h1]
    exact errNonzero_initializeQuota quota authority first second
  by_cases h2 : (operation == 2) = true
  · rw [ite_eq_right h1, ite_eq_left h2]
    exact errNonzero_reserveQuota quota authority first second
  · rw [ite_eq_right h1, ite_eq_right h2]
    exact errNonzero_fail (by decide)

/-- A successful `parse2` returns the first account and the account
reached by `nextCursor` from it, in the original state. -/
theorem parse2_ok_components {input quota authority : Ptr}
    {ix : LeanSVM.ByteSlice} {programId : Ptr} {state result : SvmState}
    (h : Input.parse2 input state = .ok (quota, authority, ix, programId) result) :
    quota = Input.firstAccount input ∧
      AccountView.nextCursor quota state = .ok authority state := by
  unfold Input.parse2 at h
  rw [bind_ok_iff] at h
  obtain ⟨n, s1, hn, h⟩ := h
  simp only [Input.numAccounts, rawLoadU64_ok_iff] at hn
  obtain ⟨-, hs1⟩ := hn
  rw [hs1] at h
  rw [bind_ok_iff] at h
  obtain ⟨u, s2, hreq, h⟩ := h
  cases u
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs2⟩ := hreq
  rw [hs2] at h
  dsimp only at h
  rw [bind_ok_iff] at h
  obtain ⟨acc1, s3, hacc1, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨after1, s4, -, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨after, s5, -, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨ixLen, s6, -, h⟩ := h
  simp only [pure_ok_iff] at h
  obtain ⟨htuple, -⟩ := h
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨hq, ha, -, -⟩ := htuple
  have hs3 : s3 = state := (nextCursor_ok_iff _ _ _ _).mp hacc1 |>.1
  refine ⟨hq, ?_⟩
  rw [hq, ha]
  rwa [hs3] at hacc1

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : entrypoint input state = .ok () result := by
    cases hentry : entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [hentry] at accepted
      obtain ⟨-, rfl⟩ := Prod.mk.inj accepted
      simp
    | err c s' =>
      exfalso
      have hc := errNonzero_entrypoint input state c s' hentry
      unfold SolanaM.runEntry at accepted
      rw [hentry] at accepted
      obtain ⟨rfl, -⟩ := Prod.mk.inj accepted
      exact hc rfl
  unfold entrypoint at hok
  rw [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, hok⟩ := hok
  simp only [Input.numAccounts, rawLoadU64_ok_iff] at hcount
  obtain ⟨-, hs⟩ := hcount
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s2, hreq, hok⟩ := hok
  cases u
  rw [require_ok_iff] at hreq
  obtain ⟨-, hs⟩ := hreq
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨parsed, s3, hparsed, hok⟩ := hok
  obtain ⟨quota, auth, ix, programId⟩ := parsed
  obtain ⟨hq, hnext⟩ := parse2_ok_components hparsed
  have hauth : auth = authority := by
    rw [hq, second] at hnext
    exact (SvmStep.ok.inj hnext).1.symm
  have hs3 : s3 = state := (PureM.parse2 input).eq_state hparsed
  rw [hs3, hq, hauth] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s4, hlen, hok⟩ := hok
  cases u
  rw [require_ok_iff] at hlen
  obtain ⟨-, hs⟩ := hlen
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s5, hnd1, hok⟩ := hok
  cases u
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff _ Err.invalidAccountData state s5).mp hnd1
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s6, hnd2, hok⟩ := hok
  cases u
  obtain ⟨-, hs⟩ := (requireNonDup_ok_iff _ Err.invalidAccountData state s6).mp hnd2
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s7, hw, hok⟩ := hok
  cases u
  obtain ⟨-, hs⟩ := (requireWritable_ok_iff _ Err.invalidAccountData state s7).mp hw
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s8, hsign, hok⟩ := hok
  cases u
  obtain ⟨signed, hs⟩ := (requireSigner_ok_iff authority
    Err.missingRequiredSignature state s8).mp hsign
  rw [hs] at hok
  refine ⟨signed, ?_⟩
  rw [bind_ok_iff] at hok
  obtain ⟨u, s9, howner, hok⟩ := hok
  cases u
  rw [requireKeyEq_ok_iff] at howner
  obtain ⟨-, hs⟩ := howner
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨size, s10, hsize, hok⟩ := hok
  simp only [AccountView.dataLen, rawLoadU64_ok_iff] at hsize
  obtain ⟨-, hs⟩ := hsize
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨u, s11, hquota, hok⟩ := hok
  cases u
  rw [require_ok_iff] at hquota
  obtain ⟨-, hs⟩ := hquota
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨operation, s12, hoperation, hok⟩ := hok
  simp only [loadU64_ok_iff] at hoperation
  obtain ⟨-, hs⟩ := hoperation
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨first, s13, hfirst, hok⟩ := hok
  simp only [loadU64_ok_iff] at hfirst
  obtain ⟨-, hs⟩ := hfirst
  rw [hs] at hok
  rw [bind_ok_iff] at hok
  obtain ⟨secondArg, s14, hsecond, hok⟩ := hok
  simp only [loadU64_ok_iff] at hsecond
  obtain ⟨-, hs⟩ := hsecond
  rw [hs] at hok
  by_cases hop1 : (operation == 1) = true
  · rw [ite_eq_left hop1] at hok
    exfalso
    have hrej := initializeQuotaRejectsInitialized (Input.firstAccount input)
      authority first secondArg state (by rw [initialized]; decide)
    rw [SolanaM.runEntry, hok] at hrej
    exact hrej.1 rfl
  by_cases hop2 : (operation == 2) = true
  · rw [ite_eq_right hop1, ite_eq_left hop2] at hok
    exact (reserveQuota_ok_storedAuthority hok).2
  · rw [ite_eq_right hop1, ite_eq_right hop2] at hok
    simp [SolanaM.fail] at hok
