import ShrincsGolfCandidate.BigRung.M.Ver.VTreeState

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

def chainAct (d : Input) (g c x : ℕ) (v : BitVec 129) := Spec.walk (Spec.wordAF 7 d.gc g d.idx) c (31-x) v x

def ptrs (d : Input) (u : ℕ) : List (Reg × Word) := [(.x14,D (slot d.tree u)),(.x15,D (bitpos d.tree u))]

theorem Head.ptr {d xs g u u' s t} (h : Head d xs g u s) (j : Delta s t (ptrs d u') []) : Head d xs g u' t :=
  h.move (j.pass (by intro r hr; cases r <;> first | contradiction | rfl) (fun _ _ => rfl)) (j.reg _ rfl) (j.reg _ rfl)

theorem vis_ne {a k : Word} (h : visible a) (hk : ¬ visible k) : a ≠ k := fun eq => hk (eq ▸ h)

theorem chain_walk {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u c x s}
    (h : Head d xs g u s) (pc : s.pc = B.entry + 96) (hc : c < 3) (hu : u < 22) (hg : g < 7) (hx : x < 32)
    (reg : s.getReg .x16 = D c) (word : d.src.getByte (D (1392+4*g+c)) = byte x) :
    let act := chainAct d g c x (value d.src d.tree u)
    ∃ t, Reaches H image s t (33+15*x) (33+144*x) (Spec.qtrace H act) ∧ t.pc = B.entry+152 ∧
      Limbs t (Spec.eval H act) ∧ Delta s t (ptrs d (u+1)) [] := by
  obtain ⟨l,rL,pcL,nL,dL⟩ := load B H s d.tree u 96 100 B.loadChain pc d.ht hu (by decide) h.cur h.bit
  have hl := h.same dL
  rw [value_congr_high d.ht hu (fun a ha => h.high a (by omega))] at nL
  obtain ⟨i,stI,pcI,ir,im⟩ := B.chainIndex l pcL trivial
  have dI : Delta l i (ptrs d (u+1)) [] := by
    constructor
    · have r14 : l.getReg .x14 + 16 = D (slot d.tree (u+1)) := hl.cur ▸ nextSlot _ _
      have r15 : l.getReg .x15 + 1 = D (bitpos d.tree (u+1)) := hl.bit ▸ nextBit _ _
      intro r hr; cases r <;> first | contradiction | exact (ir _ (by decide)).trans r14 | exact (ir _ (by decide)).trans r15 | exact ir _ (by decide)
    · intro a ha; rw [im]; exact if_neg (vis_ne ha (by decide))
  have hi := hl.ptr dI
  have h16 : l.getReg .x16 = D c := (dL.reg _ rfl).trans reg
  have ix : i.getReg .x7 = D (4*g+c) := by
    have eq : i.getReg .x7 = shl (l.getReg .x19) 2 + l.getReg .x16 := ir _ (by decide)
    rw [eq,hl.group,h16,show shl (D g) 2 = D (g*4) from shiftD g 2 (by omega) (by decide), ← BitVec.ofNat_add]; congr 1; omega
  have addr : i.getReg .x7 + signExtend12 1392 = D (1392+4*g+c) := by
    rw [ix,show signExtend12 1392 = D 1392 from rfl,← BitVec.ofNat_add]; congr 1; omega
  obtain ⟨v,rV,pcV,rv13,vr,vm⟩ := digit H i (B.chainDigit i pcI) (Or.inr rfl) addr (by omega) (by omega : x < 256)
    ((byte_congr_high (by omega) (by omega) hi.high).trans word)
  have dV : Delta i v [] [] := ⟨fun r hr => vr _ (by cases r <;> first | contradiction | decide),fun a _ => vm a⟩
  obtain ⟨j,stJ,pcJ,jr,jm⟩ := B.chainSteps v (by rw [pcV,pcI,BitVec.add_assoc]; rfl) trivial
  have dJ : Delta v j [] [] := by
    constructor
    · intro r hr; cases r <;> first | contradiction | exact jr _ (by decide)
    · intro a ha; rw [jm]; exact if_neg (vis_ne ha (by decide))
  have before : Delta s j (ptrs d (u+1)) [] := ((dL.trans dI).trans dV).trans dJ
  have hj := h.ptr before
  have v16 : v.getReg .x16 = D c := (vr _ (by decide)).trans ((dI.reg _ rfl).trans h16)
  have cw : j.getMem 136 = Spec.CW (byte c) (byte (31-x)) := by
    have eq : j.getMem 136 = bor (shl (sub 31 (v.getReg .x13)) 8) (v.getReg .x16) := jm _
    rw [eq,rv13,v16]; exact VLAYER.cw_word 32 x c hx (by decide) (by omega)
  have w0 : j.getMem 128 = d.tag g 7 := by
    have eq : j.getMem 128 = v.getMem 128 := jm _
    have ei : i.getMem 128 = bor (l.getReg .x20) 7 := im _
    rw [eq,vm,ei,hl.base]; rfl
  have nj : Normal j (value d.src d.tree u) := nL.copy (by
    intro a lo up; have neq {k : Word} (hh : k.toNat < 144) : a ≠ k := fun eq => by subst a; omega
    rw [jm,overlay,if_neg (neq (by decide)),overlay,vm,im,overlay,if_neg (neq (by decide))]; rfl)
  have link : j.getReg .x30 = B.entry+152 := jr _ (by decide)
  obtain ⟨t,rW,pcT,lim,dt⟩ := walk B H j (d.tag g 7) c (31-x) x (value d.src d.tree u) pcJ
    (by rw [link]; exact B.even 152 (by decide)) ((jr _ (by decide)).trans rv13) (by omega) (by omega) w0 cw nj hj.pads.1 hj.pads.2
  rw [d.tagval (by omega) (by decide)] at rW lim
  exact ⟨t,((((rL.trans (Reaches.of_steps stI)).trans rV).trans (Reaches.of_steps stJ)).trans rW).of_eq (by omega) (by omega)
    (by simp only [List.nil_append,chainAct]),pcT.trans link,lim,before.trans dt⟩

theorem chain {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs ends g u c x s}
    (h : Head d xs g u s) (pc : s.pc = B.entry + 96) (hc : c < 3) (hu : u < 22) (hg : g < 7) (hx : x < 32)
    (reg : s.getReg .x16 = D c) (word : d.src.getByte (D (1392+4*g+c)) = byte x)
    (pack : Packed .gb ends s) (len : ends.length = c) :
    let act := chainAct d g c x (value d.src d.tree u)
    ∃ t, Reaches H image s t (46+15*x) (46+144*x) (Spec.qtrace H act) ∧
      t.pc = (if c+1 = 3 then B.entry+204 else B.entry+96) ∧ t.getReg .x16 = D (c+1) ∧
      Head d xs g (u+1) t ∧ Packed .gb (ends ++ [Spec.eval H act]) t := by
  let act := chainAct d g c x (value d.src d.tree u)
  obtain ⟨j,rJ,pcJ,lim,dJ⟩ := chain_walk B H d h pc hc hu hg hx reg word
  have hj := h.ptr dJ
  have rc : j.getReg .x16 = D c := (dJ.reg _ rfl).trans reg
  have hb : ends.length < Buffer.gb.size := by change ends.length < 3; omega
  obtain ⟨ok,form⟩ := store_form Buffer.gb .x16 ends.length (Spec.eval H act) hb (by rw [len]; exact rc) lim
  obtain ⟨p,stP,pcP,pr,pm⟩ := B.putChain j pcJ ok
  have rn : j.getReg .x16 + 1 = D (c+1) := by rw [rc]; exact (BitVec.ofNat_add c 1).symm
  have dp : Delta j p [(.x16,D (c+1))] (Buffer.gb.writes ends.length (Spec.eval H act)
      (bor (j.getMem Buffer.gb.bitmap) (shl (Lib.W (Spec.xbit (Spec.eval H act))) (D ends.length)))) := by
    refine ⟨?_,fun a _ => (pm a).trans (congrArg (fun words => overlay j.getMem words a) form)⟩
    intro r hr; cases r <;> first | contradiction | exact (pr _ (by decide)).trans rn | exact pr _ (by decide)
  have packP := (pack.noWrite (by omega) dJ).push _ hb dp
  have pass := dp.pass (by intro r hr; cases r <;> first | contradiction | rfl) (Buffer.outside_writes _ _ hb _ _)
  have hp := hj.move pass ((dp.reg _ rfl).trans hj.cur) ((dp.reg _ rfl).trans hj.bit)
  obtain ⟨t,rT,pcT,dt⟩ := branchNe H p (start:=200) (yes:=96) (no:=204) (i:=c+1) (limit:=3) (B.chainNext p pcP) pcP rfl rfl
    (dp.reg _ rfl) (pr _ (by decide)) (by omega) (by decide)
  exact ⟨t,((rJ.trans (Reaches.of_steps stP)).trans rT).of_eq (by omega) (by omega) (by simp),pcT,
    (dt.reg _ rfl).trans (dp.reg _ rfl),hp.same dt,packP.noWrite (by simp; change ends.length+1 ≤ 3; omega) dt⟩

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.chain
