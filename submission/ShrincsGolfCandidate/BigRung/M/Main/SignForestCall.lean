import ShrincsGolfCandidate.BigRung.M.Main.Blocks.SignForestBlocks
import ShrincsGolfCandidate.BigRung.M.Main.SignForestState

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches read128 tailBit)
open ShrincsGolfCandidate.BigRung.Spec
open SignContracts

abbrev fb := Blocks.Sign.forest
abbrev treeSlots (i : ℕ) := InSlots (1+18*i) 18
def Temp (a : Word) : Prop := Scratch a ∨ (1384 ≤ a.toNat ∧ a.toNat < 1432)

theorem indexAddr_eq {s : MachineState} {j : Fin FOREST_TREES} (ix : s.getReg .x8 = BitVec.ofNat 64 j) :
    indexAddr s 3 1320 = BitVec.ofNat 64 (1320 + 8*j) ∧
    indexAddr s 4 712 = rootAddr j ∧ indexAddr s 4 720 = rootAddr j + 8 := by
  unfold indexAddr; rw [ix]; fin_cases j <;> decide

theorem tail_same {s t : MachineState} {b : ℕ} (hb : b < 256)
    (same : ∀ a, InTail a → t.getMem a = s.getMem a) : Rv.tailBit t b = Rv.tailBit s b := by
  unfold Rv.tailBit Rv.tailDw; rw [same]
  change 5328 ≤ (5328 + 8*(b/64)) % 2^64 ∧ (5328 + 8*(b/64)) % 2^64 < 5360; omega

theorem slot_same {s t : MachineState} {j : ℕ} (hj : j < 205)
    (same : ∀ a, InSlots j 1 a → t.getMem a = s.getMem a) : sigSlot t j = sigSlot s j := by
  unfold sigSlot read128; rw [same, same]
  all_goals simp only [InSlots,BitVec.toNat_ofNat,BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl]; omega

structure TreeExit (H : Hash) (sk : SecretKey) (d : BitVec 256) (j : Fin FOREST_TREES)
    (s t : MachineState) : Prop where
  pc : t.pc = fb.start.search.entry + 220
  ix : t.getReg .x8 = BitVec.ofNat 64 j
  sp : t.getReg .x2 = s.getReg .x2
  root : read128 t 8192 = (eval H (treeProg sk d j)).1
  packed : PackedTree t j (eval H (treeProg sk d j)).2
  mem : ∀ a, ¬ Temp a → ¬ treeSlots j a → ¬ InTail a → t.getMem a = s.getMem a
  bits : TailFrame s t (117 + 11*j) 11

theorem treeCalls {H sk R n d s} (tree : StreefSpec H fb.tree sk) (j : Fin FOREST_TREES)
    (hn : n < DIGEST_CUTOFF) (admit : Admissible d) (inv : ForestInv H sk R n d j s)
    (pc : s.pc = fb.start.search.entry + 200) (ix : s.getReg .x8 = BitVec.ofNat 64 j) :
    ∃ t k cy, Reaches H Image.signImage s t k cy (qtrace H (treeProg sk d j)) ∧
      k ≤ 2^30 + 1007 ∧ cy ≤ 2^31 + 1007 ∧ TreeExit H sk d j s t := by
  have ja := j.isLt; change j.val < 4 at ja
  have hact : accessValid (indexAddr s 3 1320) 8 = true := by rw [(indexAddr_eq ix).1]; fin_cases j <;> decide
  obtain ⟨u,steps₁,pc₁,link₁,rho,sp₁,ix₁,mem₁⟩ := fb.callRank s pc hact
  have small := admit.2 j
  have rhoNat : Dig.UNRANK.rhoN u = digestRank d j := by
    rw [Dig.UNRANK.rhoN,rho,(indexAddr_eq ix).1,inv.rho,BitVec.toNat_ofNat,Nat.mod_eq_of_lt];
    exact lt_trans small (by decide)
  have rankPre : Dig.UNRANK.Pre u := ⟨rhoNat ▸ small,sp₁.trans inv.sp,
    fun k hk => (mem₁ _).trans (inv.fixed.loaded k hk),link₁ ▸ fb.even212⟩
  obtain ⟨v,run₂,ret₂,post₂⟩ := (Dig.UNRANK.contract fb.rank H).call (Reaches.of_steps steps₁) pc₁ rankPre
  rw [link₁] at ret₂
  obtain ⟨w,steps₃,pc₃,link₃,a0₃,sp₃,ix₃,mem₃⟩ := fb.callTree v ret₂
  have vix : v.getReg .x8 = BitVec.ofNat 64 j := (post₂.regs _ (by decide)).trans (ix₁.trans ix)
  have wsp : w.getReg .x2 = s.getReg .x2 := sp₃.trans ((post₂.regs _ (by decide)).trans sp₁)
  have prior (a : Word) (out : a.toNat < 1384 ∨ 1432 ≤ a.toNat) : w.getMem a = s.getMem a :=
    (mem₃ _).trans ((post₂.mem _ out).trans (mem₁ _))
  have argSlots (a : Word) (ha : treeSlots j a) : w.getMem a = 0 := by
    change 2048+16*(1+18*j.val) ≤ a.toNat ∧ a.toNat < 2048+16*(1+18*j.val+18) at ha
    rw [prior _ (by omega)]; exact inv.fresh _ (by omega) (by omega)
  have argBits (k : ℕ) (hk : k < CHILD_VALUES) : Rv.tailBit w (117+11*j.val+k) = false := by
    change k < 11 at hk
    rw [tail_same (s := s) (by omega) (fun a ha => prior a (Or.inr (by unfold InTail at ha; omega))),
      inv.tail _ (by omega) (Or.inr (by omega)),highCounterBit hn (by omega)]
  obtain ⟨t,k,cy,run,ks,cs,ret,root,vals,paths,tail,mem,sp',ix',_⟩ :=
    tree w j (digestIndex d).toNat (digestChild d j) (digestRank d j) pc₃ j.isLt (a0₃.trans vix)
      (wsp.trans inv.sp) (fun a ha => (prior _ (Or.inr (by change 1432 ≤ (16776288 + 8*a) % 2^64; omega))).trans
        (inv.fixed.loaded a ha)) (link₃ ▸ fb.even220) ((prior _ (by decide)).trans inv.fixed.idxMem)
      inv.fixed.idxBound ((prior _ (Or.inl (by change (1288+8*j.val)%2^64 < 1384; omega))).trans (inv.ct j))
      (BitVec.isLt _) small (fun g => by rw [Dig.UNRANK.getByte_congr mem₃,post₂.rev,rhoNat])
      (fun g k hk => by rw [Dig.UNRANK.getByte_congr mem₃,post₂.word _ _ hk,rhoNat])
      (fun i => (prior _ (Or.inl (by have := i.isLt; change (32+8*i.val)%2^64 < 1384; omega))).trans (inv.fixed.key i))
      argSlots argBits (fun a ha => (prior _ (Or.inl (by change (176+8*a)%2^64 < 1384; omega))).trans (inv.fixed.cb a ha))
      (fun a ha => (prior _ (Or.inl (by change (232+8*a)%2^64 < 1384; omega))).trans (inv.fixed.nb a ha))
  have limit := (Dig.UNRANK.subset_facts (Dig.UNRANK.rhoN u % 21) (Nat.mod_lt _ (by decide))).2.1
  refine ⟨t,_,_,((run₂.trans (Reaches.of_steps steps₃)).trans run).of_eq rfl rfl rfl,by omega,by omega,
    ⟨ret.trans link₃,ix'.trans (ix₃.trans vix),sp'.trans wsp,root,⟨vals,paths⟩,?_,?_⟩⟩
  · intro a htemp hs ht; rw [mem a (fun h => htemp (.inl h)) hs ht]; apply prior
    by_contra! h; exact htemp (.inr ⟨h.1,h.2⟩)
  · intro b hb h; rw [tail b hb h]; exact tail_same hb (fun a ha => prior _ (Or.inr (by unfold InTail at ha; omega)))

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.treeCalls
