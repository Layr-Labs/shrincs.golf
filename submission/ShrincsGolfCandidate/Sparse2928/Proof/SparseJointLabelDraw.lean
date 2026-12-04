import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawn
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
set_option maxHeartbeats 380000
set_option maxRecDepth 8100
attribute [local irreducible] live projectedGame jointGame

def mergeWord (g : Table Site) (hi : SparseBlindGame.HighTable Site) (s : Site) : BitVec 256 := hi s ++ g s

def labelSplit : UpperWords×LowerWords ≃ Table Site×SparseBlindGame.HighTable Site where
  toFun :=fun z=>(jointLow z.2 z.1,jointHigh z.2 z.1)
  invFun :=fun z=>(fun s=>mergeWord z.1 z.2 (.inr s),fun s=>mergeWord z.1 z.2 (.inl s))
  left_inv := by
    rintro ⟨u,l⟩
    apply Prod.ext
    · funext s;exact (UpperSecurity.word_split u s).symm
    · funext s;exact (LowerSecurity.word_split l s).symm
  right_inv := by
    rintro ⟨g,hi⟩
    have anti (s : Site) := (splitWord 129 127).right_inv (g s,hi s)
    apply Prod.ext
    · funext s;cases s with
      | inl d=>exact congrArg Prod.fst (anti (.inl d))
      | inr d=>exact congrArg Prod.fst (anti (.inr d))
    · funext s;cases s with
      | inl d=>exact congrArg Prod.snd (anti (.inl d))
      | inr d=>exact congrArg Prod.snd (anti (.inr d))

theorem label_uniform :
    𝒮[labelSplit <$> ($ᵗ (UpperWords×LowerWords))]=𝒮[$ᵗ (Table Site×SparseBlindGame.HighTable Site)] :=
  evalSPMF_map_bijective_uniform_cross _ labelSplit labelSplit.bijective

theorem labels_independent {α : Type} (k : Table Site→SparseBlindGame.HighTable Site→ProbComp α) :
    𝒮[($ᵗ UpperWords) >>= fun u=>($ᵗ LowerWords) >>= fun l=>k (jointLow l u) (jointHigh l u)]=
    𝒮[($ᵗ Table Site) >>= fun g=>($ᵗ SparseBlindGame.HighTable Site) >>= fun hi=>k g hi] := by
  have left:=SecPlanting.Circuit.uniform_product UpperWords LowerWords
  have right:=SecPlanting.Circuit.uniform_product (Table Site) (SparseBlindGame.HighTable Site)
  have law:=congrArg (fun (m : SPMF (Table Site×SparseBlindGame.HighTable Site))=>m >>= fun v=>𝒮[k v.1 v.2]) (label_uniform.trans right)
  rw [evalSPMF_map,left] at law
  simpa only [evalSPMF_bind,evalSPMF_map,evalSPMF_pure,bind_map_left,bind_assoc,pure_bind,labelSplit,Equiv.coe_fn_mk] using law

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.labels_independent
