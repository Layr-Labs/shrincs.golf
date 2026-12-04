import ShrincsGolfCandidate.BigRung.M.Main.SignForestRoot
import ShrincsGolfCandidate.BigRung.M.Sig.Callers

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (tailField tailField_testBit)
open SignContracts

abbrev layerSuffix (H : Hash) (sk : SecretKey) (d : BitVec 256) :=
  layersSign frozen sk (digestIndex d).toNat 0 (eval H (forestSpec sk d)).1 frozen.d

def signatureParts (H : Hash) (sk : SecretKey) (R : BitVec 128) (n : ℕ) (d : BitVec 256) (ls : List Layers.Part) : SigParts :=
  ⟨R,n,ls.map Prod.fst,(eval H (forestSpec sk d)).2,ls.map Prod.snd⟩

private theorem layers_shape (H : Hash) (sk : SecretKey) (idx : ℕ) : ∀ (fuel i : ℕ) (M : BitVec 128) (ls : List Layers.Part),
    i+fuel ≤ frozen.d → eval H (layersSign frozen sk idx i M fuel) = some ls → ls.length = fuel ∧
    ∀ j < fuel, let part := ls.getD j default; let L := frozen.layer (i+j)
      part.1 < 2^L.ctrBits ∧ part.2.1.length = L.l ∧ part.2.2.length = L.h := by
  intro fuel; induction fuel with
  | zero =>
    intro i M ls _ value; change some [] = some ls at value; cases value
    exact ⟨rfl,fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ fuel ih =>
    intro i M ls count value
    let L := frozen.layer i; let q := idx / 2^frozen.off i
    rcases search_cases H (layerInput i q M) (decodeDigits L) (fun _ => rfl) (2^L.ctrBits) 0 with
      ⟨failed,_,_⟩ | ⟨c,hc,x,found,digits,_,_⟩
    · simp only [layersSign,eval_bind] at value; rw [failed] at value; contradiction
    · rw [Nat.zero_add] at found digits
      let r := eval H (otsTree L sk i (q / 2^L.h) (q % 2^L.h) (some x))
      simp only [layersSign,eval_bind] at value; rw [found] at value; simp only [eval_bind] at value
      cases rest : eval H (layersSign frozen sk idx (i+1) r.1 fuel) with
      | none => rw [rest] at value; contradiction
      | some ps =>
        rw [rest] at value; change some ((c,r.2.1,r.2.2)::ps) = some ls at value; cases value
        obtain ⟨len,shape⟩ := ih (i+1) r.1 ps (by omega) rest
        refine ⟨by simp [len],?_⟩; intro j hj; cases j with
        | zero => exact ⟨hc,otsTree_record_length H L sk i q x (frozen_digitsOk _ _ _ (by omega) digits)⟩
        | succ j => simpa only [List.getD_cons_succ,show i+(j+1) = i+1+j by omega] using shape j (by omega)

private theorem ctr_at (ls : List Layers.Part) (j : ℕ) : (ls.map Prod.fst).getD j 0 = (ls.getD j default).1 :=
  List.getD_map ls default Prod.fst

private theorem part_at (ls : List Layers.Part) (j : ℕ) : (ls.map Prod.snd).getD j ([],[]) = (ls.getD j default).2 :=
  List.getD_map ls default Prod.snd

theorem signature_shape {H sk R n d ls} (hn : n < DIGEST_CUTOFF) (found : eval H (layerSuffix H sk d) = some ls) :
    SigWellFormed frozen (signatureParts H sk R n d ls) := by
  obtain ⟨len,shape⟩ := layers_shape H sk (digestIndex d).toNat frozen.d 0 _ ls (by simp) found
  simp only [Nat.zero_add] at shape
  refine ⟨hn,by simpa [signatureParts] using len,?_,?_,?_,by simpa [signatureParts] using len,?_⟩
  · intro j hj; exact (ctr_at ls j ▸ (shape j hj).1)
  · simp [signatureParts,forest_eval]; rfl
  · intro j hj; let i : Fin FOREST_TREES := ⟨j,hj⟩
    let good (p : List (BitVec 129) × List (BitVec 128)) := p.1.length = frozen.nsig ∧ p.2.length = frozen.a
    exact (congrArg good (forest_part H sk d i)).mpr (tree_shape H sk d i)
  · intro j hj; unfold signatureParts; simp only [part_at]; exact (shape j hj).2

private theorem noLayerBit {b : ℕ} (h : b < 25 ∨ (117 ≤ b ∧ b < 161) ∨ 254 ≤ b) : ¬ Layers.Since Layers.Bits 0 b := by
  rintro ⟨i,_,hc | he⟩
  · obtain ⟨hl,hh⟩ := hc; have low := (show ∀ j : Fin LAYERS, 25 ≤ layerCounterBit j by decide) i
    have high := (Layers.layout i).2.2.2.2.1; omega
  · obtain ⟨hl,hh⟩ := he; obtain ⟨_,_,high,low,_⟩ := Layers.layout i; omega

theorem packedOutput {H sk R n d ls s t} (hn : n < DIGEST_CUTOFF) (found : eval H (layerSuffix H sk d) = some ls)
    (written : Prefix H sk R n d 4 s) (frame : Layers.RestFrame 0 s t)
    (packed : ∀ i : Fin LAYERS, Layers.Packed i (ls.getD i default) t) :
    Sig.signOutput t = encodeSig frozen (signatureParts H sk R n d ls) := by
  have slots (z : ℕ) (hz : z < 73) : sigSlot t z = sigSlot s z := by
    apply slot_same (by omega); intro a ha; apply frame.slot
    · rw [Layers.allSlots_iff]; unfold InSlots at ha; omega
    · rintro ⟨i,_,hs⟩; have bound := (Layers.layout i).1; unfold Layers.Slots InSlots at hs; unfold InSlots at ha; omega
  have forestAt (j : Fin FOREST_TREES) : PackedTree t j (eval H (treeProg sk d j)).2 := by
    have four : j.val < 4 := j.isLt
    exact (written.tree j four).transfer (fun z hl hh => slots z (by omega))
      (fun b hl hh => frame.bit b (by omega) (noLayerBit (by omega)))
  have untouched (b : ℕ) (hb : b < 256) (outside : b < 25 ∨ 254 ≤ b) : Rv.tailBit t b = n.testBit b := by
    rw [frame.bit b hb (noLayerBit (by omega))]; exact written.tail b hb (by omega)
  apply Sig.signOutput_of_recorded _ _ (signature_shape hn found)
  · refine ⟨(slots 0 (by decide)).trans written.rand,?_,?_,?_,?_,?_,?_⟩
    · change tailField t 0 25 = n; apply Nat.eq_of_testBit_eq; intro b
      rw [tailField_testBit _ _ _ _ (by decide)]; by_cases hb : b < 25
      · simp [hb,untouched b (by omega) (Or.inl hb)]
      · simp [hb,highCounterBit hn (by omega : 25 ≤ b)]
    · intro i; change tailField t (layerCounterBit i) 23 = (ls.map Prod.fst).getD i 0
      rw [ctr_at,← (Layers.layout i).2.2.2.2.2.1]; exact (packed i).counter
    · intro j u; unfold signatureParts; simp only [forest_part]; exact (forestAt j).value u u.isLt
    · intro j e; unfold signatureParts; simp only [forest_part]; exact (forestAt j).path e e.isLt
    · intro i c; unfold signatureParts; simp only [part_at]; exact (packed i).value c c.isLt
    · intro i e; unfold signatureParts; simp only [part_at]; exact (packed i).path e e.isLt
  · exact (untouched 254 (by decide) (by decide)).trans (highCounterBit hn (by decide))
  · exact (untouched 255 (by decide) (by decide)).trans (highCounterBit hn (by decide))

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.signature_shape
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.packedOutput
