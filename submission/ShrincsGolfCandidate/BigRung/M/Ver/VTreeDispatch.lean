import ShrincsGolfCandidate.BigRung.M.Ver.VTreeGroupEnd

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

theorem dispatch {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s} (flag : Bool)
    (h : Head d xs g u s) (pc : s.pc = B.entry+80) (hg : g < 7)
    (rev : d.src.getByte (D (1384+g)) = byte flag.toNat) :
    ∃ t, Reaches H image s t 2 2 [] ∧ t.pc = (if flag then B.entry+88 else B.entry+236) ∧ Head d xs g u t := by
  have addr : s.getReg .x19 + signExtend12 1384 = D (1384+g) := by
    rw [h.group,show signExtend12 1384 = D 1384 from rfl,← BitVec.ofNat_add,Nat.add_comm]
  obtain ⟨j,rJ,pcJ,reg,jr,jm⟩ := digit H s (B.rev s pc) (Or.inl rfl) addr (by omega) (by cases flag <;> decide)
    ((byte_congr_high (by omega) (by omega) h.high).trans rev)
  have pcj : j.pc = B.entry+84 := by rw [pcJ,pc,BitVec.add_assoc]; rfl
  have st := Rv.Steps.branch (B.test j pcj)
    (show classify (.base (.BEQ .x6 .x0 152)) = some (.branch .eq .x6 .x0 152) from rfl) rfl
  have dj : Delta s j [] [] := ⟨fun r hr => jr _ (by cases r <;> first | contradiction | decide),fun a _ => jm a⟩
  refine ⟨_,(rJ.trans (Reaches.of_steps st)).of_eq rfl rfl rfl,?_,(h.same dj).same (Delta.setPC _ _)⟩
  change (if _ then _ else _) = _; rw [CmpOp.eval,reg,show j.getReg .x0 = 0 from rfl,pcj]
  cases flag <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> simp +decide [BitVec.add_assoc]

theorem hiddenReady {image : Image} (B : Blocks image) (H : Hash) (d : Input) {xs g u s n}
    (h : Head d xs g u s) (pc : s.pc = B.entry+236) (hu : u < 22) (hg : g < 7) (hn : n < 16)
    (word : d.src.getByte (D (1392+4*g+3)) = byte n) :
    ∃ t, Reaches H image s t 24 24 [] ∧ t.pc = B.entry+272 ∧ Head d xs g (u+1) t ∧
      Ready (15-n) n (value d.src d.tree u) t := by
  obtain ⟨l,rL,pcL,nL,dL⟩ := load B H s d.tree u 236 240 B.loadHidden pc d.ht hu (by decide) h.cur h.bit
  have hl := h.same dL
  rw [value_congr_high d.ht hu (fun a ha => h.high a (by omega))] at nL
  obtain ⟨i,stI,pcI,ir,im⟩ := B.hiddenIndex l pcL trivial
  have di : Delta l i (ptrs d (u+1)) [] := by
    refine ⟨?_,fun a _ => im a⟩
    have a14 : l.getReg .x14 + 16 = D (slot d.tree (u+1)) := hl.cur ▸ nextSlot _ _
    have a15 : l.getReg .x15 + 1 = D (bitpos d.tree (u+1)) := hl.bit ▸ nextBit _ _
    intro r hr; cases r <;> first | contradiction | exact (ir _ (by decide)).trans a14 | exact (ir _ (by decide)).trans a15 | exact ir _ (by decide)
  have hi := hl.ptr di
  have addr : i.getReg .x7 + signExtend12 1395 = D (1392+4*g+3) := by
    have eq : i.getReg .x7 = shl (l.getReg .x19) 2 := ir _ (by decide)
    rw [eq,hl.group,show shl (D g) 2 = D (g*4) from shiftD g 2 (by omega) (by decide),
      show signExtend12 1395 = D 1395 from rfl,← BitVec.ofNat_add]; congr 1; omega
  obtain ⟨v,rV,pcV,rv,vr,vm⟩ := digit H i (B.hiddenDigit i pcI) (Or.inr rfl) addr (by omega) (by omega : n < 256)
    ((byte_congr_high (by omega) (by omega) hi.high).trans word)
  have dv : Delta i v [] [] := ⟨fun r hr => vr _ (by cases r <;> first | contradiction | decide),fun a _ => vm a⟩
  obtain ⟨j,stJ,pcJ,jr,jm⟩ := B.shortGroup v (by rw [pcV,pcI,BitVec.add_assoc]; rfl) trivial
  have dj : Delta v j [] [] := by
    refine ⟨?_,fun a ha => (jm a).trans (if_neg (vis_ne ha (by decide)))⟩
    intro r hr; cases r <;> first | contradiction | exact jr _ (by decide)
  refine ⟨j,(((rL.trans (Reaches.of_steps stI)).trans rV).trans (Reaches.of_steps stJ)).of_eq rfl rfl rfl,pcJ,
    (hi.same dv).same dj, (jr _ (by decide)).trans rv,?_,?_⟩
  · have eq : j.getMem 136 = shl (sub 15 (v.getReg .x13)) 8 := jm _
    rw [eq,rv]; have cw := VLAYER.cw_word 16 n 0 hn (by decide) (by decide)
    change (shl (sub 15 (D n)) 8 ||| 0) = _ at cw; simpa using cw
  · apply nL.copy; intro a lo up
    rw [jm,overlay,if_neg (by rintro rfl; change 144 ≤ 136 at lo; omega),overlay,vm]; exact im a

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE
