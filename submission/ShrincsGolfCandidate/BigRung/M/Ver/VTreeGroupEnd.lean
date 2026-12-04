import ShrincsGolfCandidate.BigRung.M.Ver.VTreeChain

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

def groupAct (d : Input) (g p n : ℕ) (v : BitVec 129) := Spec.walk (Spec.wordAF 9 d.gc g d.idx) 0 p v n

structure Ready (p n : ℕ) (v : BitVec 129) (s : MachineState) : Prop where
  count : s.getReg .x13 = D n
  cw : s.getMem 136 = Spec.CW 0 (byte p)
  normal : Normal s v

theorem endGroup {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s p n v}
    (h : Head d xs g u s) (pc : s.pc = B.entry+272) (hg : g < 7) (hn : p+n < 256) (ready : Ready p n v s) :
    let act := groupAct d g p n v
    ∃ t, Reaches H image s t (23+15*n) (23+144*n) (Spec.qtrace H act) ∧
      t.pc = (if g+1 = 7 then B.entry+348 else B.entry+80) ∧ Head d (xs ++ [Spec.eval H act]) (g+1) u t := by
  obtain ⟨j,stJ,pcJ,jr,jm⟩ := B.groupSteps s pc trivial
  have dJ : Delta s j [] [] := by
    constructor
    · intro r hr; cases r <;> first | contradiction | exact jr _ (by decide)
    · intro a ha; rw [jm]; exact if_neg (vis_ne ha (by decide))
  have link : j.getReg .x30 = B.entry+284 := jr _ (by decide)
  have w : j.getMem 128 = d.tag g 9 := by have eq : j.getMem 128 = bor (s.getReg .x20) 9 := jm _; rw [eq,h.base]; rfl
  have norm : Normal j v := ready.normal.copy (by
    intro a lo up; rw [jm]; exact if_neg (by rintro rfl; change 144 ≤ 128 at lo; omega))
  have hj := h.same dJ
  obtain ⟨l,rL,pcL,lim,dL⟩ := walk B H j (d.tag g 9) 0 p n v pcJ (by rw [link]; exact B.even 284 (by decide))
    ((jr _ (by decide)).trans ready.count) (by decide) hn w ((jm 136).trans ready.cw) norm hj.pads.1 hj.pads.2
  rw [d.tagval (by omega) (by decide)] at rL lim
  let e := Spec.eval H (groupAct d g p n v)
  have hl := hj.same dL
  have hb : xs.length < Buffer.fb.size := by rw [h.len]; exact hg
  obtain ⟨ok,form⟩ := store_form Buffer.fb .x19 xs.length e hb (by rw [h.len]; exact hl.group) lim
  obtain ⟨z,stZ,pcZ,zr,zm⟩ := B.putGroup l (pcL.trans link) ok
  have rg : l.getReg .x19+1 = D (g+1) := by rw [hl.group]; exact (BitVec.ofNat_add _ _).symm
  have rb : l.getReg .x20+1048576 = d.base (g+1) := hl.base ▸ nextBase _ _
  let bm := bor (l.getMem Buffer.fb.bitmap) (shl (Lib.W (Spec.xbit e)) (D xs.length))
  have dz : Delta l z [(.x19,D (g+1)),(.x20,d.base (g+1))] (Buffer.fb.writes xs.length e bm) := by
    refine ⟨?_,fun a _ => (zm a).trans (congrArg (fun ws => overlay l.getMem ws a) form)⟩
    intro r hr; rw [← rg,← rb]; cases r <;> first | contradiction | exact zr _ (by decide)
  have header : z.getMem 576 = l.getMem 576 := by
    rw [dz.mem _ (by decide)]
    obtain ⟨_,_,_,ll,hh⟩ := Buffer.fb.layout xs.length hb
    have a1 : (576 : Word) ≠ Buffer.fb.high xs.length := by intro eq; have e1 := congrArg BitVec.toNat eq; rw [hh] at e1; change 576 = 576+16+16*_ at e1; omega
    have a2 : (576 : Word) ≠ Buffer.fb.low xs.length := by intro eq; have e2 := congrArg BitVec.toNat eq; rw [ll] at e2; change 576 = 576+8+16*_ at e2; omega
    simp only [Buffer.writes,overlay,if_neg (by decide : (576:Word) ≠ Buffer.fb.bitmap),if_neg a1,if_neg a2]
  have hz : Head d (xs++[e]) (g+1) u z := by
    refine ⟨?_,?_,(dz.reg _ rfl).trans hl.gc,dz.reg _ rfl,dz.reg _ rfl,(dz.reg _ rfl).trans hl.cur,
      (dz.reg _ rfl).trans hl.bit,header.trans hl.tag,hl.packed.push e hb dz,by simp [h.len],by omega⟩
    · intro r hr; apply Eq.trans _ (hl.savedRegs r hr); cases r <;> first | contradiction | exact dz.reg _ rfl
    · intro a ha gb fb; rw [dz.mem a ha,Buffer.outside_writes _ _ hb _ _ a fb]; exact hl.frame _ ha gb fb
  obtain ⟨t,rT,pcT,dt⟩ := branchNe H z (start:=344) (yes:=80) (no:=348) (i:=g+1) (limit:=7) (B.groupNext z pcZ)
    pcZ rfl rfl hz.group (zr _ (by decide)) (by omega) (by decide)
  exact ⟨t,((((Reaches.of_steps stJ).trans rL).trans (Reaches.of_steps stZ)).trans rT).of_eq (by omega) (by omega)
    (by simp [groupAct]),pcT,hz.same dt⟩

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.endGroup
