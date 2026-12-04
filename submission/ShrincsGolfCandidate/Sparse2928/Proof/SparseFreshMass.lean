import ShrincsGolfCandidate.Sparse2928.Proof.SparseRegisteredGate
import ShrincsGolfCandidate.Sparse2928.Proof.SparseAdvance
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable
set_option maxHeartbeats 180000
set_option maxRecDepth 6500

noncomputable def onSome {A : Type} (f : A→ℚ) : Option A→ℚ
  | none=>0
  | some k=>f k

private theorem option_fibres {A B : Type} [Fintype A] [Fintype B]
    (parse : A→Option B) (f : B→ℚ) (n : Nat)
    (count : ∀b,Nat.card {x : A // parse x=some b}=n) :
    (∑x,onSome f (parse x))=(n:ℚ)*∑b,f b := by
  have copies (b : B) : (Finset.univ.filter (fun x=>parse x=some b)).card=n := by
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card];exact count b
  rw [← Finset.sum_fiberwise Finset.univ parse (fun x=>onSome f (parse x))]
  have byValue (v : Option B) :
      (∑ x ∈ Finset.univ.filter (fun x=>parse x=v),onSome f (parse x))=
      ((Finset.univ.filter (fun x=>parse x=v)).card:ℚ)*onSome f v := by
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x=>parse x=v),onSome f v :=
        Finset.sum_congr rfl fun x hx=>congrArg (onSome f) (Finset.mem_filter.mp hx).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ = ∑ v : Option B,((Finset.univ.filter (fun x=>parse x=v)).card:ℚ)*onSome f v :=
      Finset.sum_congr rfl (fun v _=>byValue v)
    _ = _ := by
      rw [Fintype.sum_option]
      simp only [onSome,copies,mul_zero,zero_add,Finset.mul_sum]

theorem field_card : Fintype.card Fields=DigestGate.radix DigestGate.layout := by
  let e:=expand.symm.trans (DigestGate.coordinates.symm.trans (DigestGate.little DigestGate.layout))
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

noncomputable def rawRate : ℚ := (DigestGate.copies:ℚ)*DigestGate.radix DigestGate.layout/2^256

private theorem normalize (fsize count scale sum : ℚ) (hc : count≠0) :
    fsize⁻¹*(scale*sum)=(scale*count/fsize)*(count⁻¹*sum) := by
  field_simp

theorem raw_mean (f : Fields→ℚ) :
    umean (BitVec 256) (fun x=>onSome f (decode x)) = rawRate*umean Fields f := by
  have nonzero : (Fintype.card Fields:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have fibers:=option_fibres decode f DigestGate.copies real_words_uniform
  have cards : Fintype.card (BitVec 256)=2^256 := by simp
  have rate : rawRate=(DigestGate.copies:ℚ)*(Fintype.card Fields:ℚ)/(Fintype.card (BitVec 256):ℚ) := by
    unfold rawRate
    rw [field_card,cards,Nat.cast_pow,Nat.cast_ofNat]
  rw [rate]
  unfold umean
  exact (congrArg (fun s : ℚ=>(Fintype.card (BitVec 256):ℚ)⁻¹*s) fibers).trans
    (normalize _ _ _ _ nonzero)

noncomputable def paid (past : Fin life→Fields) (x : BitVec 256) : Prop :=
  ∃ t,decode x=some t ∧ registeredRoute past t

private theorem paid_value (past : Fin life→Fields) (x : BitVec 256) :
    (if paid past x then (1:ℚ) else 0)=
      onSome (fun t=>if registeredRoute past t then (1:ℚ) else 0) (decode x) := by
  cases eq : decode x with
  | none=>simp [paid,eq,onSome]
  | some t=>simp [paid,eq,onSome]

theorem raw_uniform_price :
    umean (BitVec 256 × (Fin life→Fields)) (fun pair=>if paid pair.2 pair.1 then (1:ℚ) else 0) ≤ 1/2^128 := by
  rw [splitProduct,exchange]
  simp_rw [paid_value,raw_mean]
  rw [mscale,exchange,splitProduct]
  change rawRate*umean Position rawCoverage ≤ 1/2^128
  rw [←mscale,←umean_const (A:=Position) (1/2^128:ℚ)]
  exact umean_mono (fun pos=>registered_gate_2928 pos)

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.raw_uniform_price
