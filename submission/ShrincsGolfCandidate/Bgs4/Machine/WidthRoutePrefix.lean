import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteExec
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers TablesAndCtrs Images
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def Digits (l : Layer) (v : WotsDigits) (s : MachineState) : Prop :=
  ∀ i : Fin (htL l.val),s.getByte (WidthDigitScan.ptr i.val)=BitVec.ofNat 8 (wotsNat v i.val)

def PrefixResult (sg : Bool) (l : Layer) (ans : BitVec 256) (u : MachineState) :=
  match WidthBook.decode l.val ans with
  | none => u.pc=back sg ∧ u.getReg .x10=0#64
  | some v => u.pc=base sg+180 ∧ u.getReg .x10=BitVec.ofNat 64 (htSigBase l.val) ∧
    u.getReg .x29=BitVec.ofNat 64 (htL l.val) ∧
    (∀ j : Fin (htL l.val),(u.getReg .x12).getLsbD j.val=WidthNativeFlags.digitBit l.val (wotsNat v j.val)) ∧ Digits l v u

private theorem slots : ∀ l : Layer, first l=htSigBase l.val := by decide

theorem before_emit (sg : Bool) (l : Layer) (ans : BitVec 256) (s : MachineState)
    (pc : s.pc=back sg-4) (arg : s.getReg .x10=BitVec.ofNat 64 l.val)
    (gp : s.getReg .x3=BitVec.ofNat 64 l.val) (params : HtParamsTableAt s)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64)
    (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64) :
    ∃ k c u,k≤540 ∧ c≤680 ∧ Steps (image sg) s k c u ∧ RegsPreserved routeClob s u ∧
      MemEqOutside decodeWotsMem s u ∧ PrefixResult sg l ans u := by
  obtain ⟨j,t,jb,J,F⟩ := execute sg .call l s pc trivial
  have ta : t.getReg .x10=BitVec.ofNat 64 l.val := (F.reg .x10 (by decide) (by decide)).trans arg
  have tab : HtParamsTableAt t := by
    intro q hq;simpa only [F.mem] using params q hq
  obtain ⟨k,c,u,kb,cb,K,up,uv,uf,um⟩ :=
    decodeWots_spec (donorCode sg) l.val l.isLt ans t F.pc ta tab
      ((F.mem _).trans a0) ((F.mem _).trans a1)
  have ra : t.getReg .x1=base sg+4 := F.reg .x1 (by decide) (by decide)
  rw [ra, (by cases sg <;> decide : (base sg+4) &&& ~~~1#64=base sg+4)] at up
  have reg1 : RegsPreserved routeClob s u := (F.frame trivial).trans uf (by simp) (by decide)
  have mem1 : MemEqOutside decodeWotsMem s u := (fun a ha => (um a ha).trans (F.mem a))
  have ug : u.getReg .x3=BitVec.ofNat 64 l.val := (reg1 .x3 (by decide)).trans gp
  cases dec : decodeWots l.val ans with
  | none =>
    simp only [dec] at uv
    obtain ⟨r,w,rb,R,G⟩ := execute sg .invalid l u up uv
    refine ⟨_,_,w,by omega,by omega,(J.trans K).trans R,reg1.trans (G.frame uv) (by simp) (by simp),
      fun a h => (G.mem a).trans (mem1 a h),?_⟩
    simp only [PrefixResult,WidthBook.decode,dec,Option.filter_none]
    exact ⟨G.pc,G.reg .x10 (by decide) (by decide)⟩
  | some v =>
    simp only [dec] at uv
    have rd : Ready .start l u := ⟨ug,uv.1⟩
    obtain ⟨r,w,rb,R,G⟩ := execute sg .start l u up rd
    have wl : w.getReg .x29=BitVec.ofNat 64 (htL l.val) := G.reg .x29 (by decide) (by decide)
    have wh : w.getReg .x3=BitVec.ofNat 64 l.val := G.reg .x3 (by decide) (by decide)
    have wi : w.getReg .x10=BitVec.ofNat 64 (htSigBase l.val) := (G.reg .x10 (by decide) (by decide)).trans (congrArg (BitVec.ofNat 64) (slots l))
    have wd : Digits l v w := by
      intro i
      have hl := lt_of_lt_of_le i.isLt (htL_le_23 l.val)
      have small : (v ⟨i.val,hl⟩).val<256 := by have := (v ⟨i.val,hl⟩).isLt;omega
      have orig := uv.2 ⟨i.val,hl⟩ i.isLt
      rw [MachineState.getByte,G.mem]
      apply BitVec.eq_of_toNat_eq
      simpa only [MachineState.getByte,WidthDigitScan.ptr,ADDR_DIGITS,wotsNat,dif_pos hl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] using orig
    obtain ⟨z,Z,zp,zm,_,zf,zmem⟩ := WidthDigitScan.scan_valid (scanCode sg) l dec w G.pc wh wl
      (G.reg .x30 (by decide) (by decide)) wd
    have reg2 : RegsPreserved routeClob s z :=
      (reg1.trans (c:=routeClob) (G.frame rd) (by simp) (by simp)).trans zf (by simp) (by decide)
    have mem2 : MemEqOutside decodeWotsMem s z := fun a h => (zmem a).trans ((G.mem a).trans (mem1 a h))
    have hlen := htL_le_23 l.val
    by_cases ok : WidthBook.minima l.val≤WidthBook.narrowCount l.val v
    · rw [if_pos ok] at zp
      refine ⟨_,_,z,by omega,by omega,((J.trans K).trans R).trans Z,reg2,mem2,?_⟩
      simp only [PrefixResult,WidthBook.decode,dec,Option.filter_some,decide_eq_true ok,if_true]
      refine ⟨?_,(zf .x10 (by decide)).trans wi,(zf .x29 (by decide)).trans wl,zm,?_⟩
      · exact zp.trans (by cases sg <;> decide)
      · intro i;rw [MachineState.getByte,zmem];exact wd i
    · rw [if_neg ok] at zp
      obtain ⟨z',u',zb,U,UF⟩ := execute sg .reject l z (zp.trans (by cases sg <;> decide)) trivial
      refine ⟨_,_,u',by omega,by omega,(((J.trans K).trans R).trans Z).trans U,reg2.trans (UF.frame trivial) (by simp) (by simp),
        fun a h => (UF.mem a).trans (mem2 a h),?_⟩
      simp only [PrefixResult,WidthBook.decode,dec,Option.filter_some,decide_eq_false ok,Bool.false_eq_true,if_false]
      exact ⟨UF.pc,UF.reg .x10 (by decide) (by decide)⟩

#print axioms before_emit
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
