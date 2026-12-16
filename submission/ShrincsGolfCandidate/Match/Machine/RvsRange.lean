-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SignTop

/-! # Guard and edge node ranges for `ftsRoundsM`

Every execution of `ftsRoundsM` produces a guard node below `STEP1_RADIX`
(`InStep1`) and edge nodes below `CHAIN_RADIX` (`InChain`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

namespace RvsRange

private theorem pathInv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    PathInv Q (pure a) := h

private theorem zero_chain : InChain 0 := by decide

private theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x :=
  lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))

private theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide)
  unfold InChain chainNodeOf CHAIN_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega

private theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_1 > 0 by decide)
  unfold InStep1 step1NodeOf STEP1_RADIX
  rw [BitVec.toNat_ofNat]
  apply (Nat.mod_le _ _).trans_lt
  omega

private theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)

private theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed
  split
  · exact inStep1_step1NodeOf a
  · exact chain_step1 (inChain_chainNodeOf a)

private theorem ftsChain_step1 (pos r ow d idx : Nat) :
    ∀ n st nd, InStep1 nd → PathInv InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => h
  | n + 1, st, _, _ =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)

private theorem ftsChain_in (pos r ow d idx : Nat) :
    ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) →
      PathInv InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => h rfl
  | n + 1, st, _, _, h2 =>
      PathInv.bind (Out.all _) fun a _ =>
        ftsChain_in pos r ow d idx n (st + 1) _
          (fun hn => by
            unfold ftsRed
            rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]
            exact inChain_chainNodeOf a)
          (fun h => by have := h2 h; omega)

private theorem ftsSave_in (U pos r ow d idx e : Nat) (nd : Node) (h : InChain nd)
    (hd : ¬(r = 14 ∧ d = 2)) :
    PathInv (fun x => InChain x.1 ∧ InChain x.2) (ftsChainSaveM U pos r ow d idx e nd) :=
  PathInv.bind (ftsChain_in pos r ow d idx _ 0 nd (fun _ => h) (fun h' => absurd h' hd))
    fun _ hm =>
      PathInv.bind (ftsChain_in pos r ow d idx _ _ _ (fun _ => hm) (fun h' => absurd h' hd))
        fun _ hf => ⟨hf, hm⟩

private theorem ftsGuard_in (U pos ow idx e : Nat) (nd : Node) (h : InStep1 nd) :
    PathInv (fun x => InChain x.1 ∧ InStep1 x.2) (ftsChainSaveM U pos 14 ow 2 idx e nd) := by
  have hc : CodeW.capAt U ow 14 2 = 17 := rfl
  unfold ftsChainSaveM
  rw [hc]
  by_cases he : e = 0
  · subst he
    exact PathInv.bind
      (ftsChain_in pos 14 ow 2 idx 17 0 nd (fun h => absurd h (by decide)) (fun _ => by decide))
      fun _ hm =>
        PathInv.bind
          (ftsChain_in pos 14 ow 2 idx 0 17 _ (fun _ => hm) (fun _ => by decide))
          fun _ hf => ⟨hf, chain_step1 hm⟩
  · exact PathInv.bind (ftsChain_step1 pos 14 ow 2 idx (17 - e) 0 nd h) fun _ hm =>
      PathInv.bind
        (ftsChain_in pos 14 ow 2 idx e (17 - e) _ (fun h => absurd h he) (fun _ => by omega))
        fun _ hf => ⟨hf, hm⟩

private theorem ftsGroup_in (U pos r g : Nat) (tp : Node × Node) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x) (ftsGroupM U pos r g tp) := by
  unfold ftsGroupM
  split
  · refine PathInv.bind (Out.all _) fun _ _ x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact inChain_smValue _ j
  · exact Range.each _ InChain
      (fun _ => by
        rw [map_eq_bind_pure_comp]
        exact PathInv.bind (Out.all _) fun a _ => inChain_chainNodeOf a) 8 0

private theorem ftsMergeRow_in (pos U r : Nat) (tops : List (Node × Node)) :
    PathInv (fun mg => ∀ g ∈ mg, ∀ x ∈ g, InChain x) (ftsMergeRowM pos U r tops) :=
  Range.each _ _ (fun g => ftsGroup_in U pos r g _) _ 0

private theorem seedRow_in (n : Nat) (ds : List Nat) : ∀ x ∈ seedRow n ds, InStep1 x := by
  induction n generalizing ds with
  | zero => simp [seedRow]
  | succ n ih =>
    cases n with
    | zero => simpa [seedRow] using seed_in (BitVec.ofNat 128 (ds.headD 0))
    | succ n =>
      rw [seedRow]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seed_in _
      · exact ih _ x hx

private theorem rowProgram (n : Nat) (a : OracleComp HashSpec (List (BitVec 256))) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (a >>= fun xs => pure (seedRow n (seedDiffs xs))) :=
  PathInv.bind (Out.all a) fun xs _ => pathInv_pure (seedRow_in n (seedDiffs xs))

private theorem ftsSeeds_in (seed : BitVec 128) (pos r : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InStep1 x) (if r = 14 then ftsSeedsM seed pos else pure []) := by
  split
  · exact rowProgram 2048 _
  · exact pathInv_pure (fun _ h => nomatch h)

private theorem ftsLeaves_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r ow : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (e : Nat) :
    PathInv (fun xs => ∀ x ∈ xs, InChain x.1 ∧ InStep1 x.2)
      (ftsLeavesM U seeds pos r ow tops mg e) := by
  unfold ftsLeavesM
  split
  · exact Range.each _ _
      (fun x => ftsGuard_in U pos ow x e _ (Range.getD (chain_step1 zero_chain) hs _)) 4 0
  split
  · refine pathInv_pure fun x hx => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    refine ⟨Range.getD zero_chain ?_ _, chain_step1 zero_chain⟩
    exact Range.getD (d := []) (P := fun g => ∀ y ∈ g, InChain y) (fun _ h => nomatch h) hm _
  · exact Range.each _ _
      (fun _ => PathInv.bind (Out.all _) fun a _ =>
        pathInv_pure ⟨inChain_chainNodeOf a, chain_step1 zero_chain⟩) _ 0

private theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) :
    PathInv InChain (ftsNodeM pos r ow d idx 0 a b) :=
  PathInv.bind (Out.all _) fun v _ => inChain_chainNodeOf v

private theorem ftsClimb_in (U pos r ow lf : Nat) (ds : List Nat) :
    ∀ d cur, (∀ x ∈ cur, InChain x) → (r = 14 → d ≤ 2) →
      PathInv (fun o => ∀ x ∈ o.2, InChain x) (ftsClimbM U pos r ow lf ds d cur)
  | 0, _, _, _ => fun _ h => nomatch h
  | d + 1, cur, h, hd => by
    rw [ftsClimbM]
    refine PathInv.bind
      (Range.each _ _ (fun j =>
        ftsSave_in U pos r ow d j _ (cur.getD j 0) (Range.getD zero_chain h j)
          (fun h' => by have := hd h'.1; omega)) _ 0)
      fun ch hch => ?_
    have ed : InChain (ch.getD (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) 0).2 :=
      (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InChain p.2)
        ⟨zero_chain, zero_chain⟩ hch _).2
    split
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ed
    · refine PathInv.bind (Range.each _ _ (fun _ => ftsNode_in pos r ow d _ _ _) _ 0)
        fun nxt hn =>
          PathInv.bind (ftsClimb_in U pos r ow lf ds d nxt hn (by omega)) fun o ho x hx => ?_
      rcases List.mem_append.mp hx with hx | hx
      · exact ho x hx
      · rw [List.mem_singleton.mp hx]
        exact ed

private theorem ftsOwner_in (U : Nat) (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x)
    (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (hm : ∀ g ∈ mg, ∀ x ∈ g, InChain x) (lf : Nat) (ds : List Nat) (ow : Nat) :
    PathInv OwnerOK (ftsOwnerM U seeds pos r tops mg lf ds ow) := by
  unfold ftsOwnerM
  refine PathInv.bind (ftsLeaves_in U seeds hs pos r ow tops mg hm (ds.getD 2 0)) fun lv hlv => ?_
  refine PathInv.bind
    (ftsClimb_in U pos r ow lf ds (roundL r) (lv.map Prod.fst)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hlv y hy).1)
      (by rintro rfl; decide))
    fun _ ho => ?_
  refine ⟨?_, ho⟩
  exact (Range.getD (d := (0 : Node × Node)) (P := fun p => InChain p.1 ∧ InStep1 p.2)
    ⟨zero_chain, chain_step1 zero_chain⟩ hlv lf).2

private theorem pathInv_ite_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {c : Prop}
    [Decidable c] {a b : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : PathInv P (if c then a else b)) (hf : ∀ x, P x → PathInv Q (f x)) :
    PathInv Q (if c then a >>= f else b >>= f) := by
  split_ifs at * <;> exact PathInv.bind h hf

private theorem ftsRounds_in (seed : BitVec 128) (gd : GoodDigest) :
    ∀ n tops, PathInv OwnerOK (ftsRoundsM seed gd n tops)
  | 0, _ => ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩
  | r + 1, tops => by
    rw [ftsRoundsM]
    refine pathInv_ite_bind (ftsSeeds_in seed gd.pos.nat r) fun seeds hs => ?_
    refine PathInv.bind (ftsMergeRow_in gd.pos.nat gd.pos.U r tops) fun mg hm => ?_
    refine PathInv.bind
      (Range.each _ OwnerOK (fun ow =>
        ftsOwner_in gd.pos.U seeds hs gd.pos.nat r tops mg hm (gd.ch.leaf r) _ ow) _ 0)
      fun os hos => ?_
    have ho : OwnerOK (os.getD (gd.owner r) ([], 0, [])) :=
      Range.getD (d := ([], 0, [])) ⟨chain_step1 zero_chain, fun _ h => nomatch h⟩ hos _
    refine PathInv.bind (ftsRounds_in seed gd r (os.flatMap Prod.fst)) fun t ht => ?_
    refine ⟨?_, ?_⟩
    · dsimp only
      split
      · exact ho.1
      · exact ht.1
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ht.2 z hz
      · exact ho.2 z hz

end RvsRange

attribute [local irreducible] ShrincsGolfCandidate.S2795.Scheme.seqM ftsRoundsM ftsMergeRowM

theorem owner_range : OwnerRange := by
  intro seed gd
  exact RvsRange.ftsRounds_in seed gd ROUNDS []

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
