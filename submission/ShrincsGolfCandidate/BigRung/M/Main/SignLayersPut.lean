import ShrincsGolfCandidate.BigRung.M.Main.SignLayersHead

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches tailField tailBit)
open SignContracts

structure Ready (base tree : Word) (sk : SecretKey) (idx : ℕ) (i : Fin LAYERS) (n : ℕ)
    (digits : List ℕ) (s t : MachineState) : Prop where
  pc : t.pc = tree
  link : t.getReg .x3 = base+456
  sp : t.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  index : t.getReg .x8 = BitVec.ofNat 64 i.val
  entry : t.getReg .x21 = LSearch.entryAddr i
  tau : t.getReg .x11 = BitVec.ofNat 64 (treeNo (keyIndex idx i) i)
  sel : t.getReg .x12 = BitVec.ofNat 64 (leafNo (keyIndex idx i) i)
  path : t.getReg .x13 = BitVec.ofNat 64 (2048+layerOffset i+16*(layer i).chains)
  fixed : Fixed sk idx t
  xd : ∀ j < (layer i).chains, t.getByte (M.Dig.DECODE.xdAddr j) = BitVec.ofNat 8 (digits.getD j 0)
  counter : tailField t (layerCounterBit i) (layer i).counterBits = n
  frame : SigFrame (fun _ => False) (Counter i) s t

theorem prepare {image : Image} (B : Blocks image) (H : Hash) {sk idx} {i : Fin LAYERS} {msg s r n digits}
    (inv : Inv B.search.entry sk idx i.val msg s) (found : Found B.search.entry i (keyIndex idx i) n digits s r) :
    ∃ t, Reaches H image r t 30 30 [] ∧ Ready B.search.entry B.tree sk idx i n digits s t := by
  have hrFix := inv.fixed.transfer (fun a ha => found.same a (Or.inl ha))
  obtain ⟨l,st,pc,link,av,ap,sp,ix,key,ent,mem⟩ := B.putCall r found.pc (by rw [found.entry]; exact (table_access i).2.1)
  have preSame := same_trans found.same (show Same r l from fun a _ => mem a)
  have hposReg := ap.trans (counter_pos i hrFix.loaded found.entry)
  have par := layout i
  have pos : M.Lib.PUTBITS.pos l = layerCounterBit i := by rw [M.Lib.PUTBITS.pos, hposReg, ofNat_toNat_lt (by omega)]
  have pre : M.Lib.PUTBITS.Pre l := ⟨by rw [pos]; omega, link ▸ B.evenPut⟩
  obtain ⟨u,ru,ret,post⟩ := (M.Lib.PUTBITS.contract B.put H).call (Reaches.of_steps st) pc pre
  have aval : (l.getReg .x10).toNat = n := by rw [av, found.ctr, ofNat_toNat_lt (lt_trans found.bound (by decide))]
  have vbound : (l.getReg .x10).toNat < 2^(layer i).counterBits := by rw [aval, par.2.2.2.2.2.1]; exact found.bound
  have counter : tailField u (layerCounterBit i) (layer i).counterBits = n := by
    have fj := preSame.fresh inv.fresh
    have hz := field_zero (i := i) (fun b hb => fj.bit i le_rfl b (Or.inl hb))
    have he := post.field pre (layer i).counterBits vbound (by omega) (by rwa [pos])
    rwa [pos, aval] at he
  have fixed := inv.fixed.transfer (fun a ha => (put_away post pre (core_not_tail ha)).trans (preSame a (Or.inl ha)))
  have uentry := (post.regs .x21 (by decide)).trans (ent.trans found.entry)
  have qq := (post.regs .x9 (by decide)).trans (key.trans found.keyReg)
  obtain ⟨tau,sel,path⟩ := tree_args i _ (q_lt fixed.idxBound i) fixed.loaded uentry qq
  obtain ⟨t,st',pc',link',tau',sel',path',sp',ix',ent',mem'⟩ := B.treeCall u (ret.trans link)
    (by rw [uentry]; exact (table_access i).2.2)
  have endSame : Same u t := fun a _ => mem' a
  refine ⟨t,(ru.trans (Reaches.of_steps st')).of_eq rfl rfl rfl,pc',link',
    sp'.trans ((post.regs .x2 (by decide)).trans (sp.trans found.sp)),
    ix'.trans ((post.regs .x8 (by decide)).trans (ix.trans found.index)),ent'.trans uentry,
    tau'.trans tau,sel'.trans sel,path'.trans path,fixed.transfer (fun a _ => mem' a),?_,
    (field_congr (fun b hb => endSame.bit b (bits_lt (Or.inl hb)))).trans counter,?_,?_⟩
  · intro j hj
    have haddr := M.Dig.DECODE.align_xd j (by omega)
    change 1352 ≤ _ ∧ _ < 1384 at haddr
    have keep := put_away post pre (a := alignToDword (M.Dig.DECODE.xdAddr j)) (by unfold InTail; omega)
    rw [M.Dig.DECODE.getByte_congr mem']; unfold MachineState.getByte; rw [keep,mem]; exact found.xd j hj
  · intro a ha _; exact (mem' a).trans ((put_away post pre (slot_not_tail ha)).trans (preSame a (Or.inr (Or.inl ha))))
  · intro b hb hnot
    exact (endSame.bit b hb).trans ((put_other_bit post pre _ b hb vbound (by rwa [pos])).trans (preSame.bit b hb))

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.prepare
