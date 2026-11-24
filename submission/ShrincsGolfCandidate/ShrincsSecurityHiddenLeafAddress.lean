import ShrincsGolfCandidate.ShrincsSecurityExactDigestFresh
/-! An uncovered FORS leaf's private address differs from every leaf disclosed by every signed row, even across different FORS tree numbers. -/
namespace ShrincsGolfCandidate.ShrincsSecurityHiddenLeafAddress
open ShrincsGolf SLHDSA ShrincsSecurityDigestSignature ShrincsSecuritySignedDigestFields ShrincsSecurityExactDigestFresh
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityDigestSemantics
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem parts_tree (hash : Hash) (sk : SecretKey) (m : Message) (bits : Bits) :
    (parts hash sk m bits).idxTree.val = (parse (hash (coordinate hash sk m bits))).1.1.toNat := tree _
private theorem parts_leaf (hash : Hash) (sk : SecretKey) (m : Message) (bits : Bits) :
    (parts hash sk m bits).idxLeaf.val = (parse (hash (coordinate hash sk m bits))).1.2.toNat := leaf _
private theorem parts_index (hash : Hash) (sk : SecretKey) (m : Message) (bits : Bits) (i : Fin 10) :
    forsIdx ShrincsSha2.params (parts hash sk m bits).md.toList i.val = ((parse (hash (coordinate hash sk m bits))).2 i).toNat := index _ i

private theorem same_inputs (p t : Parts) (i j : Fin 10) (h : privAddress p i = privAddress t j) :
    p.idxTree.val=t.idxTree.val ∧ p.idxLeaf.val=t.idxLeaf.val ∧ i=j ∧ forsIdx ShrincsSha2.params p.md.toList i.val = forsIdx ShrincsSha2.params t.md.toList j.val := by
  have ht : p.idxTree.val = t.idxTree.val := congrArg Adrs.tree h
  have hl : p.idxLeaf.val = t.idxLeaf.val := congrArg Adrs.word1 h
  have hg : i.val*8192 + forsIdx ShrincsSha2.params p.md.toList i.val = j.val*8192 + forsIdx ShrincsSha2.params t.md.toList j.val := congrArg Adrs.word3 h
  have hi : forsIdx ShrincsSha2.params p.md.toList i.val < 8192 := forsIdx_lt _ _ _
  have hj : forsIdx ShrincsSha2.params t.md.toList j.val < 8192 := forsIdx_lt _ _ _
  exact ⟨ht,hl,Fin.ext (by omega),by omega⟩

theorem unrevealed (hash : Hash) (sk : SecretKey) (log : Log) (m : Message) (bits : Bits) (i : Fin 10)
    (missing : (parse (hash (coordinate hash sk m bits))).2 i ∉ revealed (history hash sk log) (parse (hash (coordinate hash sk m bits))).1 i) :
    ∀ e ∈ log, ∀ j : Fin 10, privAddress (parts hash sk m bits) i ≠ privAddress (parts hash sk e.1 (answer hash sk e.1)) j := by
  intro e hm j same
  obtain ⟨ht,hl,ij,hi⟩ := same_inputs _ _ i j same
  subst j
  let x := parse (hash (coordinate hash sk m bits))
  let y := parse (hash (coordinate hash sk e.1 (answer hash sk e.1)))
  have htree : x.1.1 = y.1.1 := BitVec.eq_of_toNat_eq ((parts_tree hash sk m bits).symm.trans (ht.trans (parts_tree hash sk e.1 _)))
  have hleaf : x.1.2 = y.1.2 := BitVec.eq_of_toNat_eq ((parts_leaf hash sk m bits).symm.trans (hl.trans (parts_leaf hash sk e.1 _)))
  have hpos : x.1=y.1 := Prod.ext htree hleaf
  have hindex : x.2 i = y.2 i := BitVec.eq_of_toNat_eq ((parts_index hash sk m bits i).symm.trans (hi.trans (parts_index hash sk e.1 _ i)))
  have member : y ∈ history hash sk log := List.mem_map_of_mem hm
  apply missing
  change x.2 i ∈ revealed (history hash sk log) x.1 i
  simp only [revealed,atPosition,List.mem_toFinset,List.mem_map,List.mem_filter,beq_iff_eq]
  exact ⟨y,⟨member,hpos.symm⟩,hindex.symm⟩
end ShrincsGolfCandidate.ShrincsSecurityHiddenLeafAddress
#print axioms ShrincsGolfCandidate.ShrincsSecurityHiddenLeafAddress.unrevealed
