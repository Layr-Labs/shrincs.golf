import ShrincsGolfCandidate.Sparse2928.Proof.SparseLocalSums
import ShrincsGolfCandidate.Sparse2928.Proof.SparseMoments
namespace ShrincsGolfCandidate.Sparse2928
open scoped BigOperators

/-- Every signed moment is a cardinality after fixing how many historical edges equal the target. -/
theorem numerator_bounds {s : GuardShape} [Small s] (t : OpenRow s) {m v : Nat} (hv : v≤m)
    (hn : wordCard s≤4096) (hd : 2^s.depth≤16) :
    0≤numerator t m v ∧ numerator t m v≤(65536:Nat)^m := by
  let H:=Fin v
  let O:=Fin (m-v)
  let W:=Exponents s
  let D:=Other t.edge × W
  have h := numeric_local_correspondence H O t
  simp only [H,O,Fintype.card_fin,Nat.add_sub_of_le hv] at h
  rw [←h]
  refine ⟨by positivity,?_⟩
  have ow : Fintype.card W≤65536 := hn.trans (by decide)
  have edges : Fintype.card (Other t.edge) ≤ 2^s.depth :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have od : Fintype.card D≤65536 := by
    change Fintype.card (Other t.edge × Exponents s)≤_
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul (edges.trans hd) hn).trans (by decide)
  have upper : (jointGames H O W D (chosen t) (offpath t)).card≤65536^m := by
    apply (Finset.card_le_univ _).trans
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun]
    simp only [H,O,Fintype.card_fin]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left ow _) (Nat.pow_le_pow_left od _)).trans_eq
      ((Nat.pow_add 65536 v (m-v)).symm.trans (congrArg (65536^·) (Nat.add_sub_of_le hv)))
  exact_mod_cast upper

theorem result_bounds (s : GuardShape) [Small s] [Divergence s] (t : Edge s) {m v : Nat}
    (hv : v≤m) (hm : m≤13) (hn : wordCard s≤4096) (hd : 2^s.depth≤16) :
    0≤directIE s m v ∧ directIE s m v<placeBase := by
  rw [←rowNumerator_eq_directIE s t,rowNumerator]
  refine ⟨Finset.sum_nonneg (fun w _=>(numerator_bounds (localRow t w) hv hn hd).1),?_⟩
  calc
    _ ≤ ∑_w:Exponents s, ((65536^m:Nat):Int) := Finset.sum_le_sum (fun w _=>(numerator_bounds (localRow t w) hv hn hd).2)
    _ = ((wordCard s * 65536^m:Nat):Int) := by simp [wordCard,Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((4096*65536^13:Nat):Int) := by exact_mod_cast Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) hm)
    _ < placeBase := by decide +kernel

theorem place_injective {cs : List Cell} {f g : Cell → Int}
    (hf : ∀ c∈cs,0≤f c ∧ f c < placeBase) (hg : ∀ c∈cs,0≤g c ∧ g c < placeBase)
    (h : place cs f=place cs g) : ∀c∈cs,f c=g c := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have hf0:=hf x (List.mem_cons_self ..);have hg0:=hg x (List.mem_cons_self ..)
    change f x+(placeBase:Int)*place xs f=g x+(placeBase:Int)*place xs g at h
    have hm:=congrArg (fun n:Int=>n%placeBase) h
    simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hf0.1 hf0.2,Int.emod_eq_of_lt hg0.1 hg0.2] at hm
    have hn : (placeBase:Int)≠0 := by decide
    rw [hm,add_right_inj,mul_right_inj' hn] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl|ht
    · exact hm
    · exact ih (fun a ha=>hf a (List.mem_cons_of_mem x ha)) (fun a ha=>hg a (List.mem_cons_of_mem x ha)) h c ht

end ShrincsGolfCandidate.Sparse2928
#print axioms ShrincsGolfCandidate.Sparse2928.result_bounds
