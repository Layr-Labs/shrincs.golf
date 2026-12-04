import ShrincsGolfCandidate.BigRung.M.Tree.STreeFLoop
import ShrincsGolfCandidate.BigRung.M.Tree.STreeFRaw
import ShrincsGolfCandidate.BigRung.M.Tree.STreeFRecords
import ShrincsGolfCandidate.BigRung.M.Tree.SChild

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (SIG)

structure Pre (p : Params) (s : MachineState) : Prop where
  tree : s.getReg .x10 = word64 p.tree.val
  selected : s.getMem (word64 (1288+8*p.tree.val)) = word64 p.sel.val
  idx : s.getMem 1280 = word64 p.idx
  idxBound : p.idx < 2^39
  rankBound : p.rank < CODEWORDS
  sk : skOf s = p.sk
  rev : ∀ g : Fin child.k, s.getByte (word64 (1384+g)) = BitVec.ofNat 8 (M.Dig.UNRANK.revByte p.rank g)
  digits : ∀ g : Fin child.k, ∀ k < 4, s.getByte (word64 (1392+4*g+k)) = BitVec.ofNat 8 (M.Dig.UNRANK.wordByte p.rank g k)
  cb : s.getMem 176 = 0 ∧ s.getMem 184 = 0
  nb : ∀ j < 3, s.getMem (word64 (232+8*j)) = 0
  link : (s.getReg .x1).toNat % 2 = 0

def childParams (p : Params) (idx : p.idx < 2^39) (rank : p.rank < CODEWORDS) (c : ℕ) (hc : c < 128) : SCHILD.Params where
  sk := p.sk
  gc := ⟨p.tree.val * 128 + c, by have := p.tree.isLt; omega⟩
  idx := ⟨p.idx,idx⟩
  rank := ⟨p.rank,rank⟩
  yes := decide (c = p.sel.val)
  slot := p.slots
  bit := p.bits
  slotsOk i hi := by
    have ht := p.tree.isLt
    have val := toNat_ofNat_lt (x := p.slots+16*i) (by unfold Params.slots; omega)
    constructor <;> rw [val] <;> unfold Params.slots <;> omega
  bitsOk := by have := p.tree.isLt; unfold Params.bits; omega

theorem child_prog (p : Params) (idx rank c hc) : (childParams p idx rank c hc).child = p.leaf c := by
  change childKey _ _ _ _ (if decide (c = p.sel.val) then _ else none) = childKey _ _ _ _ (if c = p.sel.val then _ else none)
  by_cases eq : c=p.sel.val <;> simp only [eq,decide_true,decide_false,Bool.false_eq_true,if_false,if_true] <;> rfl

theorem selected_len (H : Hash) (p : Params) (idx : p.idx < 2^39) (rank : p.rank < CODEWORDS) : (eval H (p.leaf p.sel.val)).2.length = 11 := by
  have count := SCHILD.count_values H (childParams p idx rank p.sel.val p.sel.isLt)
  rw [child_prog] at count; simpa only [childParams,decide_true,if_true] using count

theorem childCall {image : Image} (B : Blocks image) (H : Hash) (p : Params) (origin : MachineState)
    (pre : Pre p origin) : ChildCall B H p origin (childCost p 12918) (childCost p 114313) := by
  intro c hc s pc link gc sel slot bit _ mem
  let cp := childParams p pre.idxBound pre.rankBound c hc
  have prog : cp.child = p.leaf c := child_prog ..
  have cp0 : SCHILD.Source cp origin := ⟨pre.sk,pre.rev,pre.digits,pre.cb⟩
  have pad : s.getMem 176 = 0 ∧ s.getMem 184 = 0 :=
    ⟨(mem _ (by unfold Scratch; decide) (by unfold Prefix; decide) (by decide)).trans pre.cb.1,
      (mem _ (by unfold Scratch; decide) (by unfold Prefix; decide) (by decide)).trans pre.cb.2⟩
  have src : SCHILD.Source cp s := cp0.move pad (by
    intro a ha hb; apply mem <;> first | (unfold Scratch; omega) | (unfold Prefix; omega) | (change ¬ (2048 ≤ _ ∧ _ < 5360); omega))
  have childPre : SCHILD.Pre cp s := ⟨src,(mem _ (by unfold Scratch; decide) (by unfold Prefix; decide) (by decide)).trans pre.idx,gc,by
    rw [sel]; by_cases eq : c=p.sel.val <;> simp [cp,childParams,eq],slot,bit,link⟩
  obtain ⟨t,run,ret,post⟩ := SCHILD.contract B.child H cp s (pc.trans B.child_at.symm) childPre
  have out := post.key; rw [prog] at out
  refine ⟨t,run.of_eq ?_ ?_ (congrArg (qtrace H) prog),ret,out,post.regs,?_⟩
  · by_cases eq : c=p.sel.val <;> simp [cp,SCHILD.steps,childParams,childCost,eq]
  · by_cases eq : c=p.sel.val <;> simp [cp,SCHILD.cycles,childParams,childCost,eq]
  · intro a ha
    by_cases zone : SCHILD.Zone a
    · change (((128 ≤ a.toNat ∧ a.toNat < 192) ∨ (512 ≤ a.toNat ∧ a.toNat < 576)) ∨
        (576 ≤ a.toNat ∧ a.toNat < 704)) ∨ (200 ≤ a.toNat ∧ a.toNat < 232) at zone
      unfold Scratch at ha
      have nosig : ¬ SIG.contains a := by change ¬ (2048 ≤ _ ∧ _ < 5360); omega
      simp only [recorded,if_neg nosig,ite_self]
      by_cases raw : a.toNat % 8 ≠ 0
      · exact raw_reaches run a raw
      · rcases (show a.toNat = 176 ∨ a.toNat = 184 by omega) with eq | eq
        · rw [eq_ofNat_of_toNat eq]; exact post.pad.1.trans pad.1.symm
        · rw [eq_ofNat_of_toNat eq]; exact post.pad.2.trans pad.2.symm
    · have frame := post.mem a zone
      change t.getMem a = SCHILD.writes a p.slots p.bits (s.getMem a) (eval H cp.child).2 at frame
      rw [prog,writes_eq] at frame
      by_cases eq : c=p.sel.val
      · rw [if_pos eq]; rw [eq] at frame
        rw [frame]; unfold recorded; split
        · rfl
        · rename_i free; change ¬ (2048 ≤ a.toNat ∧ a.toNat < 5360) at free
          have ht := p.tree.isLt; have len := selected_len H p pre.idxBound pre.rankBound
          apply writes_free <;> first | (unfold Params.slots; omega) | (unfold Params.bits; omega) | omega
      · rw [if_neg eq]; have count := post.count
        rw [prog] at count
        have empty : (eval H (p.leaf c)).2 = [] := List.length_eq_zero_iff.mp (by simpa [cp,childParams,eq] using count)
        rw [frame,empty]; rfl

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.childCall
