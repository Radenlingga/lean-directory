import LeanMultisig.Model.Proofs

/-!
Pre-work candidate lemmas for Lean Directory bounty b-018
(lean-multisig, Tier S, statement not yet published).

Title: "An approved proposal holds threshold distinct approvals from
voting members".

Assumptions (adapt when the statement appears):
* Names and signatures are as in the cloned repo at commit
  f3c2c341ea7fbb0d828462ddba584b7a213ebbba, the pure model in
  `LeanMultisig.Model.StateMachine` / `LeanMultisig.Model.Proofs`
  (same repo and commit as b-004, whose statement imports
  `LeanMultisig.Model.StateMachine`).
* The model has no reachable-state predicate, so "an approved proposal"
  is read as the output `p'` of a successful `proposalApprove` step
  whose status became `.approved ts`. The repo already proves the bare
  count (`Proofs.proposalApprove_approved_implies_threshold`:
  `p'.approved.length ≥ m.threshold`); what is missing, and proved
  here, is distinctness plus voting membership.
* Distinctness and voting membership of the *earlier* approvals cannot
  come from the step alone, so they are hypotheses on `p.approved`
  (`Nodup`, every approver has vote permission), matching the repo's
  own preservation lemma `proposalApprove_preserves_disjoint_and_nodup`.
  The new approver needs no hypothesis: the step checks membership and
  vote permission itself.
* Covered shapes: the conjunction on `p'.approved` itself, an explicit
  witness list `S` (nodup, at least `threshold` long, every element an
  approved voting member), the voter-filter length, the pairwise-distinct
  form, member-list form (`∃ mem ∈ m.members, ...`), and the
  converse direction inside one step (status approved iff the count
  reached threshold), in `≥`, `≤`, and `decide` forms.
-/

set_option warningAsError true

namespace LeanMultisig.Model

open LeanMultisig.Model.Proofs

variable {m : Multisig} {p p' : Proposal} {member : Pubkey} {now : Int}

/-! ### One successful approve step, fully characterised -/

/-- A successful `proposalApprove`: the approver is a voting member, the
proposal was active, the approver had not already approved, approvals
gain exactly that member, and the status flips to approved exactly
when the new count reaches threshold. -/
theorem proposalApprove_ok_spec
    (h : proposalApprove m p member now = .ok p') :
    m.isMember member = true ∧
    m.memberHasPermission member .vote = true ∧
    ∃ ts, p.status = .active ts ∧
      member ∉ p.approved ∧
      p'.approved = insertKeySorted member p.approved ∧
      p'.rejected = removeKey member p.rejected ∧
      p'.cancelled = p.cancelled ∧
      p'.multisig = p.multisig ∧
      p'.transactionIndex = p.transactionIndex ∧
      p'.status = (if (insertKeySorted member p.approved).length ≥ m.threshold
        then ProposalStatus.approved now else .active ts) := by
  have hreq := proposalApprove_requires_vote m p p' member now h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : member ∉ p.approved := by
        intro hmem
        exact hnotA (List.contains_iff_mem.mpr hmem)
      cases h
      exact ⟨hreq.1, hreq.2, ts, rfl, hnotMem, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => rw [hst] at h; cases h

/-- Membership in the new approval list. -/
theorem mem_approved_of_proposalApprove_ok
    (h : proposalApprove m p member now = .ok p') (k : Pubkey) :
    k ∈ p'.approved ↔ k = member ∨ k ∈ p.approved := by
  obtain ⟨-, -, -, -, -, happ, -⟩ := proposalApprove_ok_spec h
  rw [happ]
  exact mem_insertKeySorted member k p.approved

/-- The approver is now in the approval list. -/
theorem member_mem_approved_of_proposalApprove_ok
    (h : proposalApprove m p member now = .ok p') :
    member ∈ p'.approved :=
  (mem_approved_of_proposalApprove_ok h member).mpr (Or.inl rfl)

/-- The approval count grows by exactly one. -/
theorem approved_length_of_proposalApprove_ok
    (h : proposalApprove m p member now = .ok p') :
    p'.approved.length = p.approved.length + 1 := by
  obtain ⟨-, -, -, -, hnotMem, happ, -⟩ := proposalApprove_ok_spec h
  rw [happ]
  exact length_insertKeySorted_of_not_mem member p.approved hnotMem

/-- Distinctness is preserved by an approve step. -/
theorem approved_nodup_of_proposalApprove_ok
    (hnd : p.approved.Nodup)
    (h : proposalApprove m p member now = .ok p') :
    p'.approved.Nodup := by
  obtain ⟨-, -, -, -, hnotMem, happ, -⟩ := proposalApprove_ok_spec h
  rw [happ]
  exact nodup_insertKeySorted_of_not_mem member p.approved hnd hnotMem

/-- Voting membership of approvers is preserved by an approve step. -/
theorem approved_voters_of_proposalApprove_ok
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p') :
    ∀ k ∈ p'.approved, m.memberHasPermission k .vote = true := by
  obtain ⟨-, hperm, -⟩ := proposalApprove_ok_spec h
  intro k hk
  rcases (mem_approved_of_proposalApprove_ok h k).mp hk with rfl | hk
  · exact hperm
  · exact hvoters k hk

/-! ### The converse inside one step: approved iff count reached threshold -/

/-- After a successful approve, the status is `.approved now` exactly
when the approval count reached threshold. -/
theorem proposalApprove_status_approved_iff
    (h : proposalApprove m p member now = .ok p') :
    p'.status = .approved now ↔ m.threshold ≤ p'.approved.length := by
  obtain ⟨-, -, ts, -, -, happ, -, -, -, -, hstatus⟩ :=
    proposalApprove_ok_spec h
  rw [hstatus, happ]
  by_cases hge : (insertKeySorted member p.approved).length ≥ m.threshold
  · simp [hge]
  · rw [ite_eq_right hge]
    constructor
    · intro hcontra; cases hcontra
    · intro hle; exact absurd hle hge

/-- Existential-timestamp form of the same iff. -/
theorem proposalApprove_status_approved_exists_iff
    (h : proposalApprove m p member now = .ok p') :
    (∃ ts, p'.status = .approved ts) ↔ m.threshold ≤ p'.approved.length := by
  constructor
  · rintro ⟨ts, hts⟩
    obtain ⟨-, -, ts₀, -, -, happ, -, -, -, -, hstatus⟩ :=
      proposalApprove_ok_spec h
    rw [hstatus] at hts
    by_cases hge : (insertKeySorted member p.approved).length ≥ m.threshold
    · rw [happ]; exact hge
    · simp only [hge, ↓reduceIte] at hts
      cases hts
  · intro hle
    exact ⟨now, (proposalApprove_status_approved_iff h).mpr hle⟩

/-- Below threshold the proposal stays active (negated form). -/
theorem proposalApprove_not_approved_iff
    (h : proposalApprove m p member now = .ok p') :
    (¬ ∃ ts, p'.status = .approved ts) ↔ p'.approved.length < m.threshold := by
  rw [proposalApprove_status_approved_exists_iff h]
  omega

/-- `decide` (Bool) form of the threshold count. -/
theorem proposalApprove_decide_threshold_iff
    (h : proposalApprove m p member now = .ok p') :
    decide (m.threshold ≤ p'.approved.length) = true ↔
      ∃ ts, p'.status = .approved ts := by
  rw [decide_eq_true_eq]
  exact (proposalApprove_status_approved_exists_iff h).symm

/-! ### The title: threshold distinct approvals from voting members -/

/-- Main form: an approved proposal (output of a successful approve
whose status is approved) holds at least `threshold` approvals, all
distinct, all from voting members. -/
theorem approved_proposal_threshold_distinct_voters
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    m.threshold ≤ p'.approved.length ∧
    p'.approved.Nodup ∧
    ∀ k ∈ p'.approved, m.memberHasPermission k .vote = true :=
  ⟨(proposalApprove_status_approved_exists_iff h).mp happ,
   approved_nodup_of_proposalApprove_ok hnd h,
   approved_voters_of_proposalApprove_ok hvoters h⟩

/-- Same, with the status given at a fixed timestamp and the count in
`≥` form. -/
theorem approved_proposal_threshold_distinct_voters'
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p') (ts : Int)
    (happ : p'.status = .approved ts) :
    p'.approved.length ≥ m.threshold ∧
    p'.approved.Nodup ∧
    ∀ k ∈ p'.approved, m.memberHasPermission k .vote = true :=
  approved_proposal_threshold_distinct_voters hnd hvoters h ⟨ts, happ⟩

/-- Witness-list form: some nodup list of at least `threshold` keys,
each an approved voting member (take `S = p'.approved`). -/
theorem approved_proposal_exists_distinct_voters
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    ∃ S : List Pubkey, S.Nodup ∧ m.threshold ≤ S.length ∧
      ∀ k ∈ S, k ∈ p'.approved ∧ m.memberHasPermission k .vote = true := by
  obtain ⟨hlen, hnd', hvot'⟩ :=
    approved_proposal_threshold_distinct_voters hnd hvoters h happ
  exact ⟨p'.approved, hnd', hlen, fun k hk => ⟨hk, hvot' k hk⟩⟩

/-- Witness-list form with the membership side stated as `isMember`
plus vote permission. -/
theorem approved_proposal_exists_distinct_members
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved,
      m.isMember k = true ∧ m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    ∃ S : List Pubkey, S.Nodup ∧ m.threshold ≤ S.length ∧
      ∀ k ∈ S, k ∈ p'.approved ∧ m.isMember k = true ∧
        m.memberHasPermission k .vote = true := by
  obtain ⟨hlen, hnd', hvot'⟩ :=
    approved_proposal_threshold_distinct_voters hnd
      (fun k hk => (hvoters k hk).2) h happ
  obtain ⟨hmem, -⟩ := proposalApprove_ok_spec h
  refine ⟨p'.approved, hnd', hlen, fun k hk => ⟨hk, ?_, hvot' k hk⟩⟩
  rcases (mem_approved_of_proposalApprove_ok h k).mp hk with rfl | hk
  · exact hmem
  · exact (hvoters k hk).1

private theorem filter_eq_self_of_all {α : Type} {l : List α} {q : α → Bool}
    (hall : ∀ x ∈ l, q x = true) : l.filter q = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp [hall a (List.mem_cons_self),
        ih (fun x hx => hall x (List.mem_cons_of_mem a hx))]

/-- Filter form: filtering approvals to voting members still leaves at
least `threshold` (in fact all of them). -/
theorem approved_proposal_voter_filter_length
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    m.threshold ≤
      (p'.approved.filter (fun k => m.memberHasPermission k .vote)).length := by
  obtain ⟨hlen, -, hvot'⟩ :=
    approved_proposal_threshold_distinct_voters hnd hvoters h happ
  rw [filter_eq_self_of_all hvot']
  exact hlen

/-- Pairwise form: approvals are pairwise distinct. -/
theorem approved_proposal_pairwise_distinct
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    p'.approved.Pairwise (· ≠ ·) := by
  obtain ⟨-, hnd', -⟩ :=
    approved_proposal_threshold_distinct_voters hnd hvoters h happ
  exact hnd'

/-! ### Member-list form of voting membership -/

/-- `memberHasPermission k .vote = true` unpacked to the member list:
some listed member has key `k` and the vote bit. The forward direction
needs no uniqueness; the backward direction uses that `find?` returns
the first match, so it additionally assumes no earlier member with key
`k` lacks the vote bit, stated here as: every member with key `k` has
the vote bit. -/
theorem memberHasPermission_vote_iff_exists_member
    (huniq : ∀ mem ∈ m.members, mem.key = member →
      mem.permissions.has .vote = true) :
    m.memberHasPermission member .vote = true ↔
      ∃ mem ∈ m.members, mem.key = member ∧
        mem.permissions.has .vote = true := by
  unfold Multisig.memberHasPermission Multisig.findMember
  cases hfind : m.members.find? (fun mem => mem.key == member) with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨mem, hmem, hkey, -⟩
      exact List.find?_eq_none.mp hfind mem hmem (by simp [hkey])
  | some mem =>
      have hmem : mem ∈ m.members := List.mem_of_find?_eq_some hfind
      have hkey : mem.key = member := by
        have := List.find?_some hfind
        simpa using this
      constructor
      · intro hperm
        exact ⟨mem, hmem, hkey, hperm⟩
      · intro _
        dsimp only
        exact huniq mem hmem hkey

/-- Forward unpacking alone, no uniqueness needed: every approver of an
approved proposal is a listed member with the vote bit. -/
theorem approved_proposal_approvers_are_voting_members
    (hnd : p.approved.Nodup)
    (hvoters : ∀ k ∈ p.approved, m.memberHasPermission k .vote = true)
    (h : proposalApprove m p member now = .ok p')
    (happ : ∃ ts, p'.status = .approved ts) :
    m.threshold ≤ p'.approved.length ∧ p'.approved.Nodup ∧
    ∀ k ∈ p'.approved, ∃ mem ∈ m.members, mem.key = k ∧
      mem.permissions.has .vote = true := by
  obtain ⟨hlen, hnd', hvot'⟩ :=
    approved_proposal_threshold_distinct_voters hnd hvoters h happ
  refine ⟨hlen, hnd', fun k hk => ?_⟩
  have hperm := hvot' k hk
  unfold Multisig.memberHasPermission Multisig.findMember at hperm
  cases hfind : m.members.find? (fun mem => mem.key == k) with
  | none => rw [hfind] at hperm; cases hperm
  | some mem =>
      rw [hfind] at hperm
      exact ⟨mem, List.mem_of_find?_eq_some hfind,
        by have := List.find?_some hfind; simpa using this, hperm⟩

/-- The bare count without distinctness/voter hypotheses, restated from
the repo lemma in `≤` form (in case the published statement asks only
for this). -/
theorem approved_proposal_threshold_length
    (h : proposalApprove m p member now = .ok p') (ts : Int)
    (happ : p'.status = .approved ts) :
    m.threshold ≤ p'.approved.length :=
  proposalApprove_approved_implies_threshold m p p' member now ts h happ

/-! ### Reject step and the vote-run invariant -/

theorem proposalReject_ok_spec
    (h : proposalReject m p member now = .ok p') :
    ∃ ts, p.status = .active ts ∧
      p'.approved = removeKey member p.approved ∧
      (p'.status = .rejected now ∨ p'.status = .active ts) := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : p.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      refine ⟨ts, rfl, rfl, ?_⟩
      by_cases hge : (insertKeySorted member p.rejected).length ≥ m.cutoff
      · exact Or.inl (by simp [hge])
      · exact Or.inr (by simp [hge])
  | _ => rw [hst] at h; cases h

/-- Invariant of a proposal reached by approve/reject votes. -/
def VoteInv (m : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧
  (∀ k ∈ q.approved, m.memberHasPermission k .vote = true) ∧
  (∀ ts, q.status = .approved ts → m.threshold ≤ q.approved.length)

theorem voteInv_of_proposalApprove_ok
    (hinv : VoteInv m p)
    (h : proposalApprove m p member now = .ok p') :
    VoteInv m p' :=
  ⟨approved_nodup_of_proposalApprove_ok hinv.1 h,
   approved_voters_of_proposalApprove_ok hinv.2.1 h,
   fun ts happ =>
     (proposalApprove_status_approved_exists_iff h).mp ⟨ts, happ⟩⟩

theorem voteInv_of_proposalReject_ok
    (hinv : VoteInv m p)
    (h : proposalReject m p member now = .ok p') :
    VoteInv m p' := by
  obtain ⟨ts, -, happ, hstatus⟩ := proposalReject_ok_spec h
  refine ⟨?_, ?_, ?_⟩
  · rw [happ]; exact nodup_removeKey member p.approved hinv.1
  · intro k hk
    rw [happ] at hk
    exact hinv.2.1 k (mem_removeKey_imp member k p.approved hk)
  · intro ts' happ'
    rcases hstatus with hs | hs <;> rw [hs] at happ' <;> cases happ'

theorem voteInv_foldlM {ms : Multisig} :
    ∀ (votes : List (Bool × Pubkey × Int)) (q0 q : Proposal),
      VoteInv ms q0 →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) q0 = .ok q →
      VoteInv ms q := by
  intro votes
  induction votes with
  | nil =>
      intro q0 q hinv h
      simp only [List.foldlM_nil] at h
      cases h
      exact hinv
  | cons v vs ih =>
      intro q0 q hinv h
      rw [List.foldlM_cons] at h
      cases hstep : (if v.1 then proposalApprove ms q0 v.2.1 v.2.2
          else proposalReject ms q0 v.2.1 v.2.2) with
      | error e =>
          rw [hstep] at h
          cases h
      | ok q1 =>
          rw [hstep] at h
          apply ih q1 q _ h
          by_cases hv : v.1
          · rw [ite_eq_left hv] at hstep
            exact voteInv_of_proposalApprove_ok hinv hstep
          · rw [ite_eq_right hv] at hstep
            exact voteInv_of_proposalReject_ok hinv hstep


end LeanMultisig.Model

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv0 : LeanMultisig.Model.VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨by simp, by simp, by intro ts' h; simp at h⟩
  have hinv := LeanMultisig.Model.voteInv_foldlM votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.1, hinv.2.2 ts happ⟩
