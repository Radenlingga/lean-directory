import LeanBunker.Action

/-!
Pre-work candidate lemmas for Lean Directory bounty b-019
(stake-bunker, Tier S, statement not yet published).

Title: "Action.decode accepts only exact encoded lengths and 0 or 1
option flags".

Assumptions (adapt when the statement appears):
* Names and signatures are as in the cloned repo at commit
  4e44fb2329654a3661d363543300993484d6efaf, Lean package in `lean/`,
  module `LeanBunker.Action`: `Action.decode (p : Ptr) (len : UInt64) :
  SolanaM ActionView`, tag byte at `p`, lengths 73/65/(36..84)/899/2
  for tags 0/1/2/3/4, `Option` flags read by `Action.takeOpt`.
* "Accepts" is `Action.decode p len s = .ok v s'`. Decoding is pure
  (`s' = s` is part of the spec below).
* Covered shapes: `takeOpt` spec and its two success forms; full decode
  spec as a five-way disjunction (tag, exact length, fields, and for
  SetLockup the three flag bytes at their computed offsets); per-tag
  length corollaries; flag bytes are 0 or 1; SetLockup exact length
  equation and 36..84 bounds; unknown tag rejected; and the converse
  (exact lengths + 0/1 flags suffice), packaged as an existence iff.
-/

set_option warningAsError true

namespace LeanBunker.Action

open LeanSVM

variable {p len off size : UInt64} {s s' : SvmState}

/-! ### `takeOpt`: one option flag -/

/-- A successful `takeOpt`: state unchanged, flag byte present and 0 or
1, `present` matches the flag, and the next offset is exact. -/
theorem takeOpt_ok_spec {present : Bool} {valOff next : UInt64}
    (h : takeOpt p len off size s = .ok (present, valOff, next) s') :
    s' = s ∧ off < len ∧
      (s.readU8 (p + off) = 0 ∨ s.readU8 (p + off) = 1) ∧
      (present = true ↔ s.readU8 (p + off) = 1) ∧
      (present = false ↔ s.readU8 (p + off) = 0) ∧
      next = off + 1 + (if present then size else 0) ∧
      (present = true → valOff = off + 1 ∧ off + 1 + size ≤ len) ∧
      (present = false → valOff = 0) := by
  unfold takeOpt at h
  dsimp only [bind, SolanaM.bind] at h
  by_cases hlt : off < len
  · rw [decide_eq_true hlt] at h
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure] at h
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8 at h
    dsimp only at h
    by_cases hflag : s.readU8 (p + off) = 0
    · have hb : (s.readU8 (p + off) == 0) = true := beq_iff_eq.mpr hflag
      simp only [hb, ↓reduceIte] at h
      cases h
      exact ⟨rfl, hlt, Or.inl hflag, by simp [hflag], by simp [hflag],
        by simp, by simp, fun _ => rfl⟩
    · have hb : (s.readU8 (p + off) == 0) = false := beq_false_of_ne hflag
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hok : (s.readU8 (p + off) == 1 && off + 1 + size ≤ len) = true
      · rw [hok] at h
        simp only [↓reduceIte] at h
        cases h
        have hflag1 : s.readU8 (p + off) = 1 := by
          have := Bool.and_eq_true_iff.mp hok
          exact beq_iff_eq.mp this.1
        have hle : off + 1 + size ≤ len := by
          have := Bool.and_eq_true_iff.mp hok
          exact of_decide_eq_true this.2
        exact ⟨rfl, hlt, Or.inr hflag1, by simp [hflag1], by simp [hflag1],
          by simp, fun _ => ⟨rfl, hle⟩, by simp⟩
      · rw [Bool.not_eq_true _ |>.mp hok] at h
        dsimp only [bind, SolanaM.bind, SolanaM.require, SolanaM.fail] at h
        cases h
  · rw [decide_eq_false hlt] at h
    dsimp only [bind, SolanaM.bind, SolanaM.require, SolanaM.fail] at h
    cases h

/-- `takeOpt` succeeds on a 0 flag. -/
theorem takeOpt_none (hlt : off < len) (hflag : s.readU8 (p + off) = 0) :
    takeOpt p len off size s = .ok (false, 0, off + 1) s := by
  unfold takeOpt
  dsimp only [bind, SolanaM.bind]
  rw [decide_eq_true hlt]
  simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
  unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
  dsimp only
  rw [beq_iff_eq.mpr hflag]
  rfl

/-- `takeOpt` succeeds on a 1 flag whose value fits. -/
theorem takeOpt_some (hlt : off < len) (hflag : s.readU8 (p + off) = 1)
    (hle : off + 1 + size ≤ len) :
    takeOpt p len off size s = .ok (true, off + 1, off + 1 + size) s := by
  unfold takeOpt
  dsimp only [bind, SolanaM.bind]
  rw [decide_eq_true hlt]
  simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
  unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
  dsimp only
  have hb0 : (s.readU8 (p + off) == 0) = false := by
    rw [hflag]; decide
  rw [hb0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hok : (s.readU8 (p + off) == 1 && off + 1 + size ≤ len) = true := by
    simp [hflag, hle]
  rw [hok]
  rfl


/-- `takeOpt` equation from a 0/1 flag stated with `if`. -/
theorem takeOpt_eq_of_flag {present : Bool}
    (hflag : s.readU8 (p + off) = (if present then 1 else 0))
    (hlt : off < len) (hle : present = true → off + 1 + size ≤ len) :
    takeOpt p len off size s =
      .ok (present, if present then off + 1 else 0,
        off + 1 + (if present then size else 0)) s := by
  cases present with
  | false => simpa using takeOpt_none hlt hflag
  | true => simpa using takeOpt_some hlt hflag (hle rfl)

/-! ### `decode`: exact lengths and 0/1 flags -/

/-- Full decode specification. Success implies the state is unchanged,
the tag is the first byte, and one of the five exact shapes holds; for
SetLockup the length is exact given the three presence bits and each
flag byte is 0 or 1 matching its presence bit, at the offset where the
previous options end. -/
theorem decode_ok_spec {v : ActionView}
    (h : decode p len s = .ok v s') :
    s' = s ∧ 1 ≤ len ∧ v.tag = s.readU8 p ∧
      ((v.tag = 0 ∧ len = 73 ∧ v.stake = p + 1 ∧ v.target = p + 33 ∧
          v.lamports = s.readU64 (p + 65)) ∨
       (v.tag = 1 ∧ len = 65 ∧ v.stake = p + 1 ∧ v.target = p + 33) ∨
       (v.tag = 2 ∧
          len = 36 + (if v.hasUnixTs then 8 else 0) +
            (if v.hasEpoch then 8 else 0) +
            (if v.hasCustodian then 32 else 0) ∧
          v.stake = p + 1 ∧
          (v.hasUnixTs = true ↔ s.readU8 (p + 33) = 1) ∧
          (v.hasUnixTs = false ↔ s.readU8 (p + 33) = 0) ∧
          (v.hasEpoch = true ↔
            s.readU8 (p + (34 + (if v.hasUnixTs then 8 else 0))) = 1) ∧
          (v.hasEpoch = false ↔
            s.readU8 (p + (34 + (if v.hasUnixTs then 8 else 0))) = 0) ∧
          (v.hasCustodian = true ↔
            s.readU8 (p + (35 + (if v.hasUnixTs then 8 else 0) +
              (if v.hasEpoch then 8 else 0))) = 1) ∧
          (v.hasCustodian = false ↔
            s.readU8 (p + (35 + (if v.hasUnixTs then 8 else 0) +
              (if v.hasEpoch then 8 else 0))) = 0)) ∨
       (v.tag = 3 ∧ len = 899 ∧ v.index = s.readU8 (p + 1) ∧
          v.rawPk = p + 2) ∨
       (v.tag = 4 ∧ len = 2 ∧ v.threshold = s.readU8 (p + 1))) := by
  unfold decode at h
  dsimp only [bind, SolanaM.bind] at h
  by_cases hlen : len ≥ 1
  · rw [decide_eq_true hlen] at h
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure] at h
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8 at h
    dsimp only at h
    by_cases htag : s.readU8 (p + 0) = 0
    · have hb : (s.readU8 (p + 0) == TAG_WITHDRAW) = true := by
        rw [htag]; decide
      simp only [hb, ↓reduceIte] at h
      by_cases hlen73 : len = WITHDRAW_LEN
      · have hb2 : (len == WITHDRAW_LEN) = true := beq_iff_eq.mpr hlen73
        simp only [hb2, ↓reduceIte] at h
        dsimp only [bind, SolanaM.bind, SolanaM.pure, LeanSVM.loadU64,
          LeanSVM.rawLoadU64] at h
        cases h
        refine ⟨rfl, hlen, by simp, Or.inl ⟨?_, ?_, rfl, rfl, rfl⟩⟩
        · exact htag
        · exact hlen73
      · have hb2 : (len == WITHDRAW_LEN) = false := beq_false_of_ne hlen73
        simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
        dsimp only [bind, SolanaM.bind, SolanaM.fail] at h
        cases h
    · have hb : (s.readU8 (p + 0) == TAG_WITHDRAW) = false := by
        exact beq_false_of_ne htag
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases htag1 : s.readU8 (p + 0) = 1
      · have hb1 : (s.readU8 (p + 0) == TAG_AUTHORIZE_WITHDRAWER) = true := by
          rw [htag1]; decide
        simp only [hb1, ↓reduceIte] at h
        by_cases hlen65 : len = AUTHORIZE_WITHDRAWER_LEN
        · have hb2 : (len == AUTHORIZE_WITHDRAWER_LEN) = true :=
            beq_iff_eq.mpr hlen65
          simp only [hb2, ↓reduceIte] at h
          dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure] at h
          cases h
          refine ⟨rfl, hlen, by simp,
            Or.inr (Or.inl ⟨?_, ?_, rfl, rfl⟩)⟩
          · exact htag1
          · exact hlen65
        · have hb2 : (len == AUTHORIZE_WITHDRAWER_LEN) = false :=
            beq_false_of_ne hlen65
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          dsimp only [bind, SolanaM.bind, SolanaM.fail] at h
          cases h
      · have hb1 : (s.readU8 (p + 0) == TAG_AUTHORIZE_WITHDRAWER) = false := by
          exact beq_false_of_ne htag1
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases htag2 : s.readU8 (p + 0) = 2
        · have hb2 : (s.readU8 (p + 0) == TAG_SET_LOCKUP) = true := by
            rw [htag2]; decide
          simp only [hb2, ↓reduceIte] at h
          dsimp only [bind, SolanaM.bind] at h
          cases h1 : takeOpt p len 33 8 s with
          | err _ _ => rw [h1] at h; cases h
          | ok r1 s1 =>
            obtain ⟨hasUnixTs, tsOff, o1⟩ := r1
            rw [h1] at h
            dsimp only [bind, SolanaM.bind] at h
            obtain ⟨hs1, -, -, htsT, htsF, ho1, -, -⟩ := takeOpt_ok_spec h1
            rw [hs1] at h
            cases h2 : takeOpt p len o1 8 s with
            | err _ _ => rw [h2] at h; cases h
            | ok r2 s2 =>
              obtain ⟨hasEpoch, epOff, o2⟩ := r2
              rw [h2] at h
              dsimp only [bind, SolanaM.bind] at h
              obtain ⟨hs2, -, -, hepT, hepF, ho2, -, -⟩ := takeOpt_ok_spec h2
              rw [hs2] at h
              cases h3 : takeOpt p len o2 32 s with
              | err _ _ => rw [h3] at h; cases h
              | ok r3 s3 =>
                obtain ⟨hasCustodian, cuOff, o3⟩ := r3
                rw [h3] at h
                dsimp only [bind, SolanaM.bind] at h
                obtain ⟨hs3, -, -, hcuT, hcuF, ho3, -, -⟩ :=
                  takeOpt_ok_spec h3
                rw [hs3] at h
                by_cases hlenEq : o3 = len
                · have hb3 : (o3 == len) = true := beq_iff_eq.mpr hlenEq
                  simp only [hb3, ↓reduceIte] at h
                  dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
                  cases hasUnixTs <;> cases hasEpoch <;>
                    dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure,
                      LeanSVM.loadU64, LeanSVM.rawLoadU64] at h <;>
                    cases h <;>
                    refine ⟨rfl, hlen, by simp,
                      Or.inr (Or.inr (Or.inl ⟨htag2,
                        by rw [← hlenEq, ho3, ho2, ho1];
                           cases hasCustodian <;> simp,
                        rfl, by simpa using htsT, by simpa using htsF,
                        by simpa [ho1] using hepT, by simpa [ho1] using hepF,
                        by simpa [ho2, ho1] using hcuT,
                        by simpa [ho2, ho1] using hcuF⟩))⟩
                · have hb3 : (o3 == len) = false := beq_false_of_ne hlenEq
                  simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h
                  dsimp only [bind, SolanaM.bind, SolanaM.fail] at h
                  cases h
        · have hb2 : (s.readU8 (p + 0) == TAG_SET_LOCKUP) = false := by
            exact beq_false_of_ne htag2
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          by_cases htag3 : s.readU8 (p + 0) = 3
          · have hb3 : (s.readU8 (p + 0) == TAG_REPLACE_KEY) = true := by
              rw [htag3]; decide
            simp only [hb3, ↓reduceIte] at h
            by_cases hlen899 : len = REPLACE_KEY_LEN
            · have hb4 : (len == REPLACE_KEY_LEN) = true :=
                beq_iff_eq.mpr hlen899
              simp only [hb4, ↓reduceIte] at h
              dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure] at h
              cases h
              refine ⟨rfl, hlen, by simp,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, rfl, rfl⟩)))⟩
              · exact htag3
              · have : REPLACE_KEY_LEN = 899 := by decide
                rw [this] at hlen899
                exact hlen899
            · have hb4 : (len == REPLACE_KEY_LEN) = false :=
                beq_false_of_ne hlen899
              simp only [hb4, Bool.false_eq_true, ↓reduceIte] at h
              dsimp only [bind, SolanaM.bind, SolanaM.fail] at h
              cases h
          · have hb3 : (s.readU8 (p + 0) == TAG_REPLACE_KEY) = false := by
              exact beq_false_of_ne htag3
            simp only [hb3, Bool.false_eq_true, ↓reduceIte] at h
            by_cases htag4 : s.readU8 (p + 0) = 4
            · have hb4 : (s.readU8 (p + 0) == TAG_SET_THRESHOLD) = true := by
                rw [htag4]; decide
              simp only [hb4, ↓reduceIte] at h
              by_cases hlen2 : len = SET_THRESHOLD_LEN
              · have hb5 : (len == SET_THRESHOLD_LEN) = true :=
                  beq_iff_eq.mpr hlen2
                simp only [hb5, ↓reduceIte] at h
                dsimp only [bind, SolanaM.bind, SolanaM.pure, Pure.pure] at h
                cases h
                refine ⟨rfl, hlen, by simp,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, rfl⟩)))⟩
                · exact htag4
                · exact hlen2
              · have hb5 : (len == SET_THRESHOLD_LEN) = false :=
                  beq_false_of_ne hlen2
                simp only [hb5, Bool.false_eq_true, ↓reduceIte] at h
                dsimp only [bind, SolanaM.bind, SolanaM.fail] at h
                cases h
            · have hb4 : (s.readU8 (p + 0) == TAG_SET_THRESHOLD) = false := by
                exact beq_false_of_ne htag4
              simp only [hb4, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
              cases h
  · rw [decide_eq_false hlen] at h
    dsimp only [bind, SolanaM.bind, SolanaM.require, SolanaM.fail] at h
    cases h

/-- Per-tag exact lengths, as separate corollaries. -/
theorem decode_ok_len_of_tag {v : ActionView}
    (h : decode p len s = .ok v s') :
    (v.tag = 0 → len = 73) ∧ (v.tag = 1 → len = 65) ∧
    (v.tag = 3 → len = 899) ∧ (v.tag = 4 → len = 2) ∧
    (v.tag = 0 ∨ v.tag = 1 ∨ v.tag = 2 ∨ v.tag = 3 ∨ v.tag = 4) := by
  obtain ⟨-, -, -, hdisj⟩ := decode_ok_spec h
  rcases hdisj with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ |
    ⟨h1, h2, -⟩ <;>
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_,
      by simp [h1]⟩ <;>
    first
      | exact h2
      | (rw [h1] at ht; cases ht)

/-- Length-only form: the accepted length is one of the exact encoded
lengths (SetLockup given as its 36..84 range here). -/
theorem decode_ok_len_mem {v : ActionView}
    (h : decode p len s = .ok v s') :
    len = 73 ∨ len = 65 ∨ (36 ≤ len ∧ len ≤ 84) ∨ len = 899 ∨ len = 2 := by
  obtain ⟨-, -, -, hdisj⟩ := decode_ok_spec h
  rcases hdisj with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -⟩ |
    ⟨-, h2, -⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> rw [h2] <;>
      cases v.hasUnixTs <;> cases v.hasEpoch <;> cases v.hasCustodian <;>
      decide
  · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

/-- SetLockup exact length equation. -/
theorem decode_ok_setLockup_len {v : ActionView}
    (h : decode p len s = .ok v s') (htag : v.tag = 2) :
    len = 36 + (if v.hasUnixTs then 8 else 0) +
      (if v.hasEpoch then 8 else 0) + (if v.hasCustodian then 32 else 0) := by
  obtain ⟨-, -, -, hdisj⟩ := decode_ok_spec h
  rcases hdisj with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · simp [htag] at h1
  · simp [htag] at h1
  · exact h2
  · simp [htag] at h1
  · simp [htag] at h1

/-- SetLockup flag bytes are each 0 or 1. -/
theorem decode_ok_setLockup_flags {v : ActionView}
    (h : decode p len s = .ok v s') (htag : v.tag = 2) :
    (s.readU8 (p + 33) = 0 ∨ s.readU8 (p + 33) = 1) ∧
    (s.readU8 (p + (34 + (if v.hasUnixTs then 8 else 0))) = 0 ∨
      s.readU8 (p + (34 + (if v.hasUnixTs then 8 else 0))) = 1) ∧
    (s.readU8 (p + (35 + (if v.hasUnixTs then 8 else 0) +
        (if v.hasEpoch then 8 else 0))) = 0 ∨
      s.readU8 (p + (35 + (if v.hasUnixTs then 8 else 0) +
        (if v.hasEpoch then 8 else 0))) = 1) := by
  obtain ⟨-, -, -, hdisj⟩ := decode_ok_spec h
  rcases hdisj with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, h3, h4, h5, h6, h7, h8⟩ |
    ⟨h1, -⟩ | ⟨h1, -⟩
  · simp [htag] at h1
  · simp [htag] at h1
  · refine ⟨?_, ?_, ?_⟩ <;> cases hb : v.hasUnixTs <;>
      cases hc : v.hasEpoch <;> cases hd : v.hasCustodian <;>
      rw [hb] at h5 h6 h7 h8 <;> rw [hc] at h7 h8 <;>
      first
        | exact Or.inl (h4.mp hb)
        | exact Or.inr (h3.mp hb)
        | exact Or.inl (h6.mp hc)
        | exact Or.inr (h5.mp hc)
        | exact Or.inl (h8.mp hd)
        | exact Or.inr (h7.mp hd)
  · simp [htag] at h1
  · simp [htag] at h1

/-- Unknown tags are rejected (contrapositive form). -/
theorem decode_ok_tag_le_four {v : ActionView}
    (h : decode p len s = .ok v s') : v.tag ≤ 4 := by
  obtain ⟨-, -, -, -, htags⟩ := decode_ok_len_of_tag h
  rcases htags with htag | htag | htag | htag | htag <;>
    have h2 := congrArg UInt8.toNat htag <;>
    have h3 : v.tag.toNat ≤ 4 := (by rw [h2]; decide) <;>
    exact UInt8.le_iff_toNat_le.mpr h3

/-- Converse: exact encoded length and 0/1 option flags suffice for
`decode` to accept. -/
theorem decode_succeeds_of_exact
    (hcond :
      (s.readU8 p = 0 ∧ len = 73) ∨
      (s.readU8 p = 1 ∧ len = 65) ∨
      (s.readU8 p = 2 ∧ ∃ a b c : Bool,
        s.readU8 (p + 33) = (if a then 1 else 0) ∧
        s.readU8 (p + (34 + (if a then 8 else 0))) = (if b then 1 else 0) ∧
        s.readU8 (p + (35 + (if a then 8 else 0) +
          (if b then 8 else 0))) = (if c then 1 else 0) ∧
        len = 36 + (if a then 8 else 0) + (if b then 8 else 0) +
          (if c then 32 else 0)) ∨
      (s.readU8 p = 3 ∧ len = 899) ∨
      (s.readU8 p = 4 ∧ len = 2)) :
    ∃ v, decode p len s = .ok v s := by
  have htag0 : s.readU8 (p + 0) = s.readU8 p := by simp
  rcases hcond with ⟨htag, hlen⟩ | ⟨htag, hlen⟩ | ⟨htag, a, b, c, hf1, hf2, hf3, hlen⟩ |
    ⟨htag, hlen⟩ | ⟨htag, hlen⟩
  · refine ⟨{ tag := 0, stake := p + 1, target := p + 33, lamports := s.readU64 (p + 65) }, ?_⟩
    unfold decode
    dsimp only [bind, SolanaM.bind]
    have hlen1 : len ≥ 1 := by rw [hlen]; decide
    rw [decide_eq_true hlen1]
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
    dsimp only [bind, SolanaM.bind]
    rw [htag0, htag]
    simp only [TAG_WITHDRAW, beq_self_eq_true, ↓reduceIte]
    rw [hlen]
    simp only [show ((73 : UInt64) == WITHDRAW_LEN) = true from by decide,
      ↓reduceIte, SolanaM.bind, SolanaM.pure, LeanSVM.loadU64,
      LeanSVM.rawLoadU64]
    rfl
  · refine ⟨{ tag := 1, stake := p + 1, target := p + 33 }, ?_⟩
    unfold decode
    dsimp only [bind, SolanaM.bind]
    have hlen1 : len ≥ 1 := by rw [hlen]; decide
    rw [decide_eq_true hlen1]
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
    dsimp only [bind, SolanaM.bind]
    rw [htag0, htag]
    rw [hlen]
    simp [TAG_WITHDRAW, TAG_AUTHORIZE_WITHDRAWER, AUTHORIZE_WITHDRAWER_LEN,
      SolanaM.bind, SolanaM.pure]
  · have h1 : takeOpt p len 33 8 s = .ok (a, if a then 34 else 0, 34 + (if a then 8 else 0)) s := takeOpt_eq_of_flag hf1
      (by rw [hlen]; cases a <;> cases b <;> cases c <;> decide)
      (fun ha => by rw [hlen, ha]; cases b <;> cases c <;> decide)
    have h2 : takeOpt p len (34 + (if a then 8 else 0)) 8 s = .ok (b, if b then (34 + (if a then 8 else 0)) + 1 else 0, (34 + (if a then 8 else 0)) + 1 + (if b then 8 else 0)) s := takeOpt_eq_of_flag hf2
      (by rw [hlen]; cases a <;> cases b <;> cases c <;> decide)
      (fun hb => by rw [hlen, hb]; cases a <;> cases c <;> decide)
    have h3 : takeOpt p len (35 + (if a then 8 else 0) + (if b then 8 else 0)) 32 s = .ok (c, if c then (35 + (if a then 8 else 0) + (if b then 8 else 0)) + 1 else 0, (35 + (if a then 8 else 0) + (if b then 8 else 0)) + 1 + (if c then 32 else 0)) s := takeOpt_eq_of_flag hf3
      (by rw [hlen]; cases a <;> cases b <;> cases c <;> decide)
      (fun hc => by rw [hlen, hc]; cases a <;> cases b <;> decide)
    refine ⟨{ tag := 2, stake := p + 1, hasUnixTs := a, unixTs := if a then s.readU64 (p + 34) else 0, hasEpoch := b, epoch := if b then s.readU64 (p + (35 + (if a then 8 else 0))) else 0, hasCustodian := c, custodian := if c then p + (36 + (if a then 8 else 0) + (if b then 8 else 0)) else 0 }, ?_⟩
    cases a <;> cases b <;> cases c
    all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hf1 hf2 hf3 hlen h1 h2 h3
    all_goals
      unfold decode
      dsimp only [bind, SolanaM.bind]
      have hlen1 : len ≥ 1 := by rw [hlen]; decide
      rw [decide_eq_true hlen1]
      simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
      unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
      dsimp only [bind, SolanaM.bind]
      rw [htag0, htag]
      simp only [show ((2 : UInt8) == 0) = false from by decide,
        show ((2 : UInt8) == 1) = false from by decide,
        show ((2 : UInt8) == 2) = true from by decide,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [bind, SolanaM.bind]
      rw [h1]
      dsimp only
      rw [h2]
      dsimp only
      try rw [show (34 : UInt64) + 0 + 1 + 0 = 35 + 0 + 0 from by decide]
      try rw [show (34 : UInt64) + 0 + 1 + 8 = 35 + 0 + 8 from by decide]
      try rw [show (34 : UInt64) + 8 + 1 + 0 = 35 + 8 + 0 from by decide]
      try rw [show (34 : UInt64) + 8 + 1 + 8 = 35 + 8 + 8 from by decide]
      rw [h3]
      simp [hlen, SolanaM.bind, SolanaM.pure, Pure.pure, LeanSVM.loadU64,
        LeanSVM.rawLoadU64]
  · refine ⟨{ tag := 3, index := s.readU8 (p + 1), rawPk := p + 2 }, ?_⟩
    unfold decode
    dsimp only [bind, SolanaM.bind]
    have hlen1 : len ≥ 1 := by rw [hlen]; decide
    rw [decide_eq_true hlen1]
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
    dsimp only [bind, SolanaM.bind]
    rw [htag0, htag]
    rw [hlen]
    simp [TAG_WITHDRAW, TAG_AUTHORIZE_WITHDRAWER, TAG_SET_LOCKUP,
      TAG_REPLACE_KEY, REPLACE_KEY_LEN, RAW_PUBKEY_LEN, SolanaM.bind,
      SolanaM.pure]
  · refine ⟨{ tag := 4, threshold := s.readU8 (p + 1) }, ?_⟩
    unfold decode
    dsimp only [bind, SolanaM.bind]
    have hlen1 : len ≥ 1 := by rw [hlen]; decide
    rw [decide_eq_true hlen1]
    simp only [SolanaM.require, ↓reduceIte, SolanaM.pure]
    unfold LeanSVM.loadU8 LeanSVM.rawLoadU8
    dsimp only [bind, SolanaM.bind]
    rw [htag0, htag]
    rw [hlen]
    simp [TAG_WITHDRAW, TAG_AUTHORIZE_WITHDRAWER, TAG_SET_LOCKUP,
      TAG_REPLACE_KEY, TAG_SET_THRESHOLD, SET_THRESHOLD_LEN, SolanaM.bind,
      SolanaM.pure]

/-- Acceptance iff exact encoded length and 0/1 option flags. -/
theorem decode_exists_ok_iff :
    (∃ v s', decode p len s = .ok v s') ↔
      (s.readU8 p = 0 ∧ len = 73) ∨
      (s.readU8 p = 1 ∧ len = 65) ∨
      (s.readU8 p = 2 ∧ ∃ a b c : Bool,
        s.readU8 (p + 33) = (if a then 1 else 0) ∧
        s.readU8 (p + (34 + (if a then 8 else 0))) = (if b then 1 else 0) ∧
        s.readU8 (p + (35 + (if a then 8 else 0) +
          (if b then 8 else 0))) = (if c then 1 else 0) ∧
        len = 36 + (if a then 8 else 0) + (if b then 8 else 0) +
          (if c then 32 else 0)) ∨
      (s.readU8 p = 3 ∧ len = 899) ∨
      (s.readU8 p = 4 ∧ len = 2) := by
  constructor
  · rintro ⟨v, s', h⟩
    obtain ⟨-, -, htagv, hdisj⟩ := decode_ok_spec h
    rcases hdisj with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ |
      ⟨h1, h2, -, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨by rw [← htagv, h1], h2⟩
    · exact Or.inr (Or.inl ⟨by rw [← htagv, h1], h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨by rw [← htagv, h1],
        v.hasUnixTs, v.hasEpoch, v.hasCustodian, ?_, ?_, ?_, h2⟩)) <;>
        cases hb : v.hasUnixTs <;> cases hc : v.hasEpoch <;>
        cases hd : v.hasCustodian <;>
        rw [hb] at h5 h6 h7 h8 <;> rw [hc] at h7 h8 <;>
        first
          | exact h4.mp hb
          | exact h3.mp hb
          | exact h6.mp hc
          | exact h5.mp hc
          | exact h8.mp hd
          | exact h7.mp hd
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [← htagv, h1], h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [← htagv, h1], h2⟩)))
  · intro hcond
    obtain ⟨v, hv⟩ := decode_succeeds_of_exact hcond
    exact ⟨v, s, hv⟩

end LeanBunker.Action

-- Axiom check (run at compile time; expected: only propext,
-- Classical.choice, Quot.sound).

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  obtain ⟨-, -, -, hdisj⟩ := LeanBunker.Action.decode_ok_spec h
  rcases hdisj with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ |
    ⟨h1, h2, -, h3, h4, h5, h6, h7, h8⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h1, ?_, ?_, ?_, h2⟩))
    · cases hb : a.hasUnixTs <;> simp only [hb, ↓reduceIte] at h3 h4 ⊢ <;> first
        | exact h4.mp trivial
        | exact h3.mp trivial
    · cases hb : a.hasUnixTs <;> cases hc : a.hasEpoch <;>
        simp only [hb, hc, ↓reduceIte] at h5 h6 ⊢ <;>
        rw [UInt64.add_assoc] <;> first
        | exact h6.mp trivial
        | exact h5.mp trivial
    · cases hb : a.hasUnixTs <;> cases hc : a.hasEpoch <;>
        cases hd : a.hasCustodian <;>
        simp only [hb, hc, hd, ↓reduceIte] at h7 h8 ⊢ <;>
        rw [UInt64.add_assoc, UInt64.add_assoc p 35, ← UInt64.add_assoc (35 : UInt64)] <;> first
        | exact h8.mp trivial
        | exact h7.mp trivial
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
