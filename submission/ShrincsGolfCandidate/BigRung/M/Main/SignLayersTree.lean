import ShrincsGolfCandidate.BigRung.M.Main.SignLayersPut

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 lo64 hi64 tailField)
open SignContracts

def treeProg (sk : SecretKey) (idx : ℕ) (i : Fin LAYERS) (digits : List ℕ) :=
  layerProg sk i (treeNo (keyIndex idx i) i) (leafNo (keyIndex idx i) i) digits

theorem core_safe {a : Word} (h : CoreAddr a) : ¬ Scratch a ∧ ¬ AllSlots a := by
  change ¬ ((128 ≤ _ ∧ _ < 176) ∨ (192 ≤ _ ∧ _ < 232) ∨ (512 ≤ _ ∧ _ < 704) ∨
    (832 ≤ _ ∧ _ < 1232) ∨ (8192 ≤ a.toNat ∧ a.toNat < 24576)) ∧ _
  rw [allSlots_iff]; unfold CoreAddr at h; dsimp only at h; omega

theorem slots_safe {a : Word} (h : AllSlots a) : ¬ Scratch a := by
  rw [allSlots_iff] at h
  change ¬ ((128 ≤ _ ∧ _ < 176) ∨ (192 ≤ _ ∧ _ < 232) ∨ (512 ≤ _ ∧ _ < 704) ∨
    (832 ≤ _ ∧ _ < 1232) ∨ (8192 ≤ a.toNat ∧ a.toNat < 24576)); omega

theorem separate_bits (i : Fin LAYERS) {b : ℕ} (hc : Counter i b) (he : Extra i b) : False := by
  have par := layout i; obtain ⟨_,_⟩ := hc; obtain ⟨_,_⟩ := he; omega

private theorem back {image : Image} (B : Blocks image) (i : Fin LAYERS) (s : MachineState)
    (pc : s.pc = B.search.entry+484) (index : s.getReg .x8 = BitVec.ofNat 64 (i.val+1)) (cmp : s.getReg .x6 = 4) :
    Steps image s 1 1 (s.setPC (B.search.entry + (if i.val+1 = LAYERS then 488 else 304))) := by
  have st := M.Dig.DECODE.bne_steps (B.branch s pc)
  rw [pc,index,cmp] at st
  have test := (by decide : ∀ j : Fin LAYERS, BitVec.ofNat 64 (j.val+1) = (4 : Word) ↔ j.val+1 = LAYERS) i
  by_cases last : i.val+1 = LAYERS
  · rw [if_pos last]; rw [if_neg (not_not_intro (test.mpr last)), BitVec.add_assoc] at st; exact st
  · rw [if_neg last]; rw [if_pos (mt test.mp last), BitVec.add_assoc] at st; exact st

private theorem back_index (i : Fin LAYERS) : BitVec.ofNat 64 i.val + 1 = BitVec.ofNat 64 (i.val+1) := by revert i; decide

theorem found_step (B : Blocks Image.signImage) (H : Hash) (sk : SecretKey) (stree : StreeSpec H B.tree sk)
    {idx} {i : Fin LAYERS} {msg s r n digits}
    (inv : Inv B.search.entry sk idx i.val msg s) (found : Found B.search.entry i (keyIndex idx i) n digits s r) :
    let tr := treeProg sk idx i digits
    ∃ t k c, Reaches H Image.signImage r t k c (qtrace H tr) ∧ k ≤ 2^31+38 ∧ c ≤ 2^32+38 ∧
      Inv B.search.entry sk idx (i.val+1) (eval H tr).1 t ∧ LayerFrame i s t ∧ Packed i (n,(eval H tr).2) t := by
  intro tr
  obtain ⟨a,ra,h⟩ := prepare B H inv found
  have slotz := fun z (hz : Slots i z) => (h.frame.slot z (slots_all hz) id).trans (inv.fresh.slot i le_rfl z hz)
  have bitz : ∀ j < (layer i).chains, Rv.tailBit a (Image.layerExtraBit i + j) = false := by
    intro j hj
    have he : Extra i (Image.layerExtraBit i+j) := ⟨by omega,by omega⟩
    exact (h.frame.bit _ (bits_lt (Or.inr he)) (fun hc => separate_bits i hc he)).trans (inv.fresh.bit i le_rfl _ (Or.inr he))
  obtain ⟨u,k,c,ru,hk,hc,pc,root,vals,paths,tail,mem,sp,ix,_,_⟩ := stree a i _ _ digits h.pc h.entry h.tau
    (tau_lt inv.fixed.idxBound i) h.sel (Nat.mod_lt _ (by positivity)) h.path found.len found.valid h.xd h.sp
    h.fixed.loaded (h.link ▸ B.evenTree) h.fixed.key slotz bitz h.fixed.cb h.fixed.nb h.fixed.pb
  have fixed := h.fixed.transfer (fun z hz => mem z (core_safe hz).1 (fun hs => (core_safe hz).2 (slots_all hs)) (core_not_tail hz))
  have treeFrame : SigFrame (Slots i) (Extra i) a u := ⟨fun z hz hn => mem z (slots_safe hz) hn (slot_not_tail hz),
    fun b hb hn => tail b hb (by unfold Extra at hn; omega)⟩
  have packed : Packed i (n,(eval H tr).2) u :=
    ⟨(field_congr (fun b hb => treeFrame.bit b (bits_lt (Or.inl hb)) (separate_bits i hb))).trans h.counter,vals,paths⟩
  obtain ⟨v,sv,pv,cmp,ix',sp',vm⟩ := B.finish u (pc.trans h.link)
  have ind := ix'.trans (by rw [ix,h.index,back_index])
  have sb := back B i v pv ind cmp
  let t := v.setPC (B.search.entry + (if i.val+1 = LAYERS then 488 else 304))
  have same : Same u t := by
    intro z hz; change v.getMem z = _; rw [vm, if_neg (saved_ne_message hz).2, if_neg (saved_ne_message hz).1]
  have frame : LayerFrame i s t := by
    constructor
    · intro z hz hn
      exact (same z (Or.inr (Or.inl hz))).trans ((treeFrame.slot z hz hn).trans (h.frame.slot z hz id))
    · intro b hb hn
      exact (same.bit b hb).trans ((treeFrame.bit b hb (fun he => hn (Or.inr he))).trans
        (h.frame.bit b hb (fun hctr => hn (Or.inl hctr))))
  have result : u.getMem 8200 ++ u.getMem 8192 = (eval H tr).1 := root
  refine ⟨t,30+k+7+1,30+c+7+1, (((ra.trans ru).trans (Reaches.of_steps sv)).trans (Reaches.of_steps sb)).of_eq rfl rfl (by simp only [List.append_nil, List.nil_append, tr, treeProg]),
    by omega,by omega,⟨rfl,ind,sp'.trans (sp.trans h.sp),?_,?_,fixed.transfer (fun z hz => same z (Or.inl hz)),inv.fresh.next frame⟩,
    frame,packed.after ⟨fun z hz _ => same z (Or.inr (Or.inl hz)),fun b hb _ => same.bit b hb⟩⟩
  · change v.getMem 0x150 = _; rw [vm,if_neg (by decide),if_pos rfl,← result]; simp
  · change v.getMem 0x158 = _; rw [vm,if_pos rfl,← result]; simp

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.found_step
