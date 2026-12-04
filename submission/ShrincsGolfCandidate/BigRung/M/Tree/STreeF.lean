import ShrincsGolfCandidate.BigRung.M.Tree.STreeFReduce

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches Routine RegsPreserved SIG read128 tailBit)

def Work (a : Word) : Prop := Scratch a ∨ (192 ≤ a.toNat ∧ a.toNat < 232) ∨ Prefix 128 a
def PathRange (p : Params) (a : Word) : Prop := p.path ≤ a.toNat ∧ a.toNat < p.path+112
def ResultMem (H : Hash) (p : Params) (s t : MachineState) : Prop := ∀ a, ¬ Work a → ¬ PathRange p a →
  t.getMem a = recorded H p a (s.getMem a)

def steps := 1660764
def cycles := 14655713

structure Post (H : Hash) (p : Params) (s t : MachineState) : Prop where
  root : read128 t (leafAddr 0) = (eval H p.prog).1
  count : (eval H p.prog).2.1.length = 11
  slots : ∀ j < 11, read128 t (word64 (p.slots+16*j)) = lo ((eval H p.prog).2.1.getD j 0)
  bits : ∀ b < 256, tailBit t b = (tailBit s b || tailExtra (eval H p.prog).2.1 p.bits b)
  path : ∀ e < 7, read128 t (word64 (p.path+16*e)) = (eval H p.prog).2.2.getD e 0
  mem : ResultMem H p s t
  regs : RegsPreserved s t treeClobbers

theorem sigOutputs {H : Hash} {p : Params} {s t : MachineState} (mem : ResultMem H p s t)
    (len : (eval H p.prog).2.1.length = 11) (values : (eval H p.prog).2.1 = (eval H (p.leaf p.sel.val)).2) :
    (∀ j < 11, read128 t (word64 (p.slots+16*j)) = lo ((eval H p.prog).2.1.getD j 0)) ∧
    ∀ b < 256, tailBit t b = (tailBit s b || tailExtra (eval H p.prog).2.1 p.bits b) := by
  have ht := p.tree.isLt
  have sb : 2048 ≤ p.slots ∧ p.slots+288 ≤ 5328 := by unfold Params.slots; omega
  have bb : p.bits+11 ≤ 256 := by unfold Params.bits; omega
  have atSig (a : Word) (h : (p.slots ≤ a.toNat ∧ a.toNat < p.slots+176) ∨ (5328 ≤ a.toNat ∧ a.toNat < 5360)) :
      t.getMem a = writeRecords a p.slots p.bits (s.getMem a) (eval H p.prog).2.1 := by
    rw [mem a (by unfold Work Scratch Prefix; omega) (by unfold PathRange Params.path; omega),recorded,
      if_pos (show SIG.contains a by change 2048 ≤ _ ∧ _ < 5360; omega),values]
  constructor
  · intro j hj
    have part (off : ℕ) (ho : off=0 ∨ off=8) : t.getMem (word64 (p.slots+16*j+off)) = half off ((eval H p.prog).2.1.getD j 0) := by
      have addr : (word64 (p.slots+16*j+off)).toNat = p.slots+16*j+off := toNat_ofNat_lt (by omega)
      rw [atSig _ (Or.inl ⟨by omega,by omega⟩),writes_slot _ _ _ j off _ (by omega) ho (by omega) (by omega)]
    have low := part 0 (Or.inl rfl); simp only [Nat.add_zero] at low
    rw [read128,show word64 (p.slots+16*j)+8 = word64 (p.slots+16*j+8) from (BitVec.ofNat_add ..).symm,
      part 8 (Or.inr rfl),low]; exact Rv.hi64_append_lo64 _
  · intro b hb
    change (t.getMem (word64 (5328+8*(b/64)))).getLsbD _ = _
    have addr : (word64 (5328+8*(b/64))).toNat = 5328+8*(b/64) := toNat_ofNat_lt (by omega)
    rw [atSig _ (Or.inr ⟨by omega,by omega⟩),writes_bit _ _ _ _ _ (by omega) (by omega) hb]; rfl

theorem contract {image : Image} (B : Blocks image) (H : Hash) (p : Params) :
    Routine H image B.entry .x1 (Pre p) (fun _ => steps) (fun _ => cycles)
      (fun _ => qtrace H p.prog) (Post H p) := by
  intro s pc pre
  obtain ⟨t,run,head⟩ := runChildren B H p s pc pre.tree pre.selected (childCall B H p s pre) 128 (Nat.le_refl _)
  obtain ⟨v,setup,vpc,link,args,redPre,keys,regs,mm⟩ := redSetup B H p s t pre head
  obtain ⟨u,red,returned,post⟩ := REDUCE.contract B.reduce H p.node v vpc redPre
  have ret := Rv.Steps.ret (B.ret u (returned.trans link))
  have allRegs := joinRegs (joinRegs head.regs regs) (growRegs post.regs (by decide : REDUCE.clob ⊆ treeClobbers))
  have parts := prog_parts p H
  have values : (eval H p.prog).2.1 = (eval H (p.leaf p.sel.val)).2 := congrArg (fun r => r.2.1) parts.2
  have count : (eval H p.prog).2.1.length = 11 := by rw [values,selected_len H p pre.idxBound pre.rankBound]
  have allowed : ResultMem H p s u := by
    intro a hw hp
    have safe : ¬ REDUCE.Wr v a := by
      rw [REDUCE.Wr,args.height,args.ptr,pathVal]; rintro (nb | lv | path)
      · exact hw (Or.inr (Or.inl nb))
      · exact hw (Or.inr (Or.inr lv))
      · exact hp path.2
    rw [post.frame a safe,mm,head.frame a (fun h => hw (Or.inl h)) (fun h => hw (Or.inr (Or.inr h))),expected,if_pos p.sel.isLt]
  have outputs := sigOutputs allowed count values
  have pp : REDUCE.pp v = 9 := if_neg args.nonzero
  have rq : REDUCE.prog p.node v = climbAll p.node 0 7 (p.nodes H) := by rw [REDUCE.prog,args.height,keys]
  have path (e : ℕ) (he : e < 7) : read128 u (word64 (p.path+16*e)) = (eval H p.prog).2.2.getD e 0 := by
    have h := post.path args.nonzero e (args.height ▸ he)
    rw [args.ptr,REDUCE.wadd,args.selected,keys] at h
    rw [parts.2]; dsimp only [Prod.snd]; rw [REDUCE.rangeAt _ _ he]; exact h
  have root := post.root; rw [keys,args.height] at root
  have full := (((run.trans (Reaches.of_steps setup)).trans red).trans (Reaches.of_steps ret))
  refine ⟨_,full.of_eq ?_ ?_ ?_,?_,?_,count,outputs.1,outputs.2,path,allowed,allRegs⟩
  · rw [loopCost,if_pos p.sel.isLt,REDUCE.steps,args.height,pp]; rfl
  · rw [loopCost,if_pos p.sel.isLt,REDUCE.cycles,args.height,pp]; rfl
  · simpa only [rq,List.append_nil] using parts.1.symm
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [allRegs .x1 (by decide),Rv.and_not_one_of_even pre.link]
  · rw [parts.2]; exact root

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.contract
