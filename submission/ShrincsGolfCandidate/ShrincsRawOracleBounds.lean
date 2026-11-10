import ShrincsGolfCandidate.ShrincsRawOracle

/-!
# Structural raw input-block bounds

These proofs quantify over all query responses. They charge the complete framed
request length, including public seeds and address bytes. They do not measure
machine cycles or establish cryptographic security.
-/

namespace ShrincsGolfCandidate.ShrincsRawOracle

open SLHDSA OracleComp

namespace Weighted

variable {ι α β : Type} {s : OracleSpec ι}

def Bound (weight : ι → Nat) (program : OracleComp s α) (budget : Nat) : Prop :=
  IsQueryBound program budget (fun q b => weight q ≤ b) (fun q b => b - weight q)

theorem mono {weight : ι → Nat} {program : OracleComp s α} {n m : Nat}
    (h : Bound weight program n) (hle : n ≤ m) : Bound weight program m := by
  induction program using OracleComp.inductionOn generalizing n m with
  | pure x => trivial
  | query_bind q next ih =>
      change weight q ≤ n ∧ ∀ u, Bound weight (next u) (n - weight q) at h
      change weight q ≤ m ∧ ∀ u, Bound weight (next u) (m - weight q)
      exact ⟨by omega, fun u => ih u (h.2 u) (by omega)⟩

theorem bind {weight : ι → Nat} {program : OracleComp s α}
    {next : α → OracleComp s β} {n m : Nat}
    (h : Bound weight program n) (hn : ∀ x, Bound weight (next x) m) :
    Bound weight (program >>= next) (n + m) := by
  exact isQueryBound_bind (· + ·) (by intros; constructor <;> omega)
    (by intros; constructor <;> omega) h hn

theorem ofFnM {weight : ι → Nat} {k : Nat} (g : Fin k → OracleComp s α)
    (budget : Nat) (h : ∀ i, Bound weight (g i) budget) :
    Bound weight (Vector.ofFnM g) (k * budget) := by
  induction k with
  | zero => rw [Vector.ofFnM_zero]; trivial
  | succ k ih =>
      rw [Vector.ofFnM_succ]
      have hb := bind (ih (fun i => g i.castSucc) (fun i => h i.castSucc)) (fun xs =>
        bind (m := 0) (h (Fin.last k))
          (fun a => show Bound weight (pure (xs.push a) : OracleComp s _) 0 from trivial))
      simpa [Nat.add_mul] using hb

end Weighted

private abbrev core := ShrincsSha2.primitives.core

theorem query_blocks (q : TypedRequest) (budget : Nat) (h : (request q).blocks ≤ budget) :
    TypedBlockBound (query (spec := TypedSpec) q) budget := by
  exact ⟨h, fun _ => trivial⟩

theorem prf_blocks (pk sk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.prf core pk sk adrs) 1 := by
  apply query_blocks
  exact le_of_eq ((tweakRequest_fixed_blocks 1 5 pk (addressBytes adrs) sk.toList).1 (by simp))

theorem f_blocks (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.f core pk adrs x) 1 := by
  apply query_blocks
  exact le_of_eq ((tweakRequest_fixed_blocks 0 4 pk (core.adrsToKey adrs)
    ([x].flatMap Vector.toList)).1 (by simp))

theorem t35_blocks (pk : ShrincsSha2.Node) (adrs : Adrs)
    (xs : Vector ShrincsSha2.Node 35) :
    TypedBlockBound (ShrincsFullOracle.tl core pk adrs xs.toList) 10 := by
  apply query_blocks
  apply le_of_eq
  apply (tweakRequest_fixed_blocks 0 4 pk (core.adrsToKey adrs)
    (xs.toList.flatMap Vector.toList)).2.2
  simp [List.length_flatMap]

theorem chain_blocks (pk : ShrincsSha2.Node) (adrs : Adrs) (x : ShrincsSha2.Node)
    (start steps : Nat) :
    TypedBlockBound (ShrincsFullOracle.publicProgram core
      (chainM core pk adrs x start steps)) steps := by
  induction steps with
  | zero => trivial
  | succ steps ih =>
      change TypedBlockBound (simulateQ _ (chainM core pk adrs x start steps >>=
        fun y => PublicHash.f core pk (adrs.setHashAddress (start + steps)) y)) _
      rw [simulateQ_bind]
      exact Weighted.bind ih (fun y => f_blocks pk (adrs.setHashAddress (start + steps)) y)

theorem wotsTops_blocks (sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.wotsTops core sk pk adrs) 560 := by
  apply Weighted.ofFnM (budget := 16)
  intro i
  exact Weighted.bind (prf_blocks pk sk _) (fun start => chain_blocks pk _ start 0 15)

theorem wotsPk_blocks (sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    TypedBlockBound (ShrincsFullOracle.wotsPk core sk pk adrs) 570 :=
  Weighted.bind (wotsTops_blocks sk pk adrs) (fun tops => t35_blocks pk _ tops)

theorem topNode_blocks (pk : ShrincsSha2.Node) (height index : Nat)
    (hh : height ≤ 9) (hi : index < 512) (left right : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.xmssNode core pk
      (GeneralHypertree.layerAdrs 4 0) height index left right) 1 := by
  apply query_blocks
  have hkey : core.adrsToKey (xmssNodeAdrs (GeneralHypertree.layerAdrs 4 0) height index) =
      addressBytes (xmssNodeAdrs (GeneralHypertree.layerAdrs 4 0) height index) := by
    apply Concrete.sha2AdrsKey_eq_compressed
    · have hheight : Adrs.Fits 4 height = true := by
        exact decide_eq_true (by omega)
      have hindex : Adrs.Fits 4 index = true := by
        exact decide_eq_true (by omega)
      change (⟨4, 0, 2, 0, height, index⟩ : Adrs).isCanonical = true
      simp only [Adrs.isCanonical, hheight, hindex, AddrType.ofCode]
      decide
    · change Adrs.Fits 1 4 = true
      decide
    · change Adrs.Fits 8 0 = true
      decide
  change (tweakRequest 0 4 pk
    (core.adrsToKey (xmssNodeAdrs (GeneralHypertree.layerAdrs 4 0) height index))
    ([left, right].flatMap Vector.toList)).blocks ≤ 1
  rw [hkey]
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    le_of_eq (topTreeNode_blocks pk height index hh hi left right)

/-- The subtree's leaf interval stays in the 512-leaf top tree. This invariant
also bounds every internal-node address reached by the recursive traversal. -/
theorem topSubtree_blocks (sk pk : ShrincsSha2.Node) (height index : Nat)
    (hh : height ≤ 9) (hi : (index + 1) * 2^height ≤ 512) :
    TypedBlockBound (PerfectMerkleTree.merkleRootM
      (ShrincsFullOracle.xmssLeaf core sk pk (GeneralHypertree.layerAdrs 4 0))
      (ShrincsFullOracle.xmssNode core pk (GeneralHypertree.layerAdrs 4 0))
      height index) (571 * 2^height - 1) := by
  induction height generalizing index with
  | zero => exact wotsPk_blocks sk pk _
  | succ height ih =>
      have hp : 0 < 2^height := pow_pos (by decide) _
      have hl : (2 * index + 1) * 2^height ≤ 512 := by
        rw [pow_succ] at hi
        nlinarith
      have hr : (2 * index + 1 + 1) * 2^height ≤ 512 := by
        rw [pow_succ] at hi
        nlinarith
      have hidx : index < 512 := by
        rw [pow_succ] at hi
        nlinarith
      have hb := Weighted.bind (ih (2 * index) (by omega) hl) (fun left =>
        Weighted.bind (ih (2 * index + 1) (by omega) hr) (fun right =>
          topNode_blocks pk (height + 1) index hh hidx left right))
      change TypedBlockBound _ _ at hb
      change TypedBlockBound (_ >>= _) _
      convert hb using 1
      rw [pow_succ]
      omega

theorem typed_keygen_blocks (skSeed skPrf pkSeed : ShrincsSha2.Node) :
    TypedBlockBound (ShrincsFullOracle.keygen ShrincsSha2.validated core
      skSeed skPrf pkSeed) 292351 := by
  have ht := topSubtree_blocks skSeed pkSeed 9 0 (by decide) (by decide)
  exact Weighted.bind (m := 0) ht (fun root => by trivial)

/-- All 32-byte secrets and all public seeds, for every possible raw answer. -/
theorem keygen_blocks (publicSeed : ShrincsSha2.Node) (secret : ShrincsGolf.SecretKey) :
    BlockBound (keygen publicSeed secret) 292351 := by
  apply lower_blocks
  exact Weighted.bind (m := 0)
    (typed_keygen_blocks (ShrincsCompact.secretSeed secret)
      (ShrincsCompact.randomizerSeed secret) publicSeed) (fun keys => by trivial)

end ShrincsGolfCandidate.ShrincsRawOracle

#print axioms ShrincsGolfCandidate.ShrincsRawOracle.keygen_blocks
