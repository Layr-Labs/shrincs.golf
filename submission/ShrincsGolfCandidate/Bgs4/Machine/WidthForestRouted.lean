import ShrincsGolfCandidate.Bgs4.Machine.WidthForestPaths
import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteFlags

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers Images
open WidthForestPaths WidthForestCall
open WidthRoute (Effect Emitter bits emitMem routeMem SignFlags VerifyFlags)

set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

abbrev Digits (r : Fin BGS_N) (s : MachineState) : Prop :=
  ∀ j : Fin 7,(s.getByte (ADDR_DIGITS+BitVec.ofNat 64 j.val)).toNat=((bgsUnrank r) j).val

def suffix (l : Row) (r : Fin BGS_N) :=
  WidthFlags.owner (bgsUnrank r) ++ (if l.val=0 then WidthFlags.auth 6 else [])

private theorem toDecode {s t : MachineState} (h : MemEqOutside bgsUnrankMem s t) :
    MemEqOutside decodeWotsMem s t := by
  intro a out;apply h;intro r hr
  simp only [bgsUnrankMem,List.mem_singleton] at hr;subst r
  have := out (0x1300,0x1318) (by decide);dsimp at *;omega

private theorem decodeFrame {s t : MachineState} (h : MemEqOutside decodeWotsMem s t) :
    MemEqOutside routeMem s t := fun a ha => h a (fun r hr => ha r (List.mem_append_left _ hr))

private theorem emitFrame {s t : MachineState} (h : MemEqOutside emitMem s t) :
    MemEqOutside routeMem s t := fun a ha => h a (fun r hr => ha r (List.mem_append_right _ hr))

private theorem digits_frame {s t : MachineState} {r : Fin BGS_N} (mem : MemEqOutside emitMem s t) (dig : Digits r s) :
    Digits r t := by
  intro j
  have small : (ADDR_DIGITS+BitVec.ofNat 64 j.val).toNat=0x1300+j.val := by
    simp only [ADDR_DIGITS,BitVec.toNat_add,BitVec.toNat_ofNat]; have := j.isLt;omega
  rw [mem.getByte (by decide) _ (by intro q hq;simp only [emitMem,List.mem_cons] at hq
                                    rcases hq with rfl|rfl|h <;> first | contradiction | skip
                                    all_goals rw [small] <;> dsimp <;> have := j.isLt <;> omega)]
  exact dig j

private theorem equal_frame {s t : MachineState} (h : ∀ a,t.getMem a=s.getMem a) {rs} : MemEqOutside rs s t := fun a _ => h a

theorem routed_bgs (sg : Bool) (cur : MachineState → Nat) (eff : Effect)
    (emitter : Emitter sg cur eff) (View : List Bool → MachineState → Prop)
    (index_ok : ∀ {fs s},View fs s → cur s≤fs.length)
    (keep : ∀ {fs s t},fs.length≤184 → MemEqOutside decodeWotsMem s t → View fs s → View fs t)
    (add : ∀ {fs xs s t},fs.length+xs.length≤184 → View fs s → eff s fs.length xs t → View (fs++xs) t)
    (fs : List Bool) (l : Row) (r : Fin BGS_N) (s : MachineState)
    (pc : s.pc=back (side sg)-4) (digit : s.getReg .x10=BitVec.ofNat 64 r.val)
    (row : s.getReg .x8=BitVec.ofNat 64 l.val) (idx : s.getReg .x20=BitVec.ofNat 64 fs.length)
    (cap : fs.length+13≤184) (dp : BgsDpTableAt s) (init : View fs s) :
    ∃ k c t,k≤968 ∧ c≤968 ∧ Steps (WidthRoute.image sg) s k c t ∧ t.pc=back (side sg) ∧
      RegsPreserved clob s t ∧ MemEqOutside routeMem s t ∧ Digits r t ∧ View (fs++suffix l r) t := by
  obtain ⟨na,a,ab,A,pa⟩ := execute sg .caller l s pc trivial
  have ad : BgsDpTableAt a := by intro i hi j hj;simpa only [MachineState.getHalfword,pa.mem] using dp i hi j hj
  obtain ⟨nb,cb,b,bb,bb',B,bp,br,bx,bn,bw,rb,mb,bd⟩ := first_emit (loaded sg) a pa.pc r
    ((pa.reg .x10 (by decide) (by decide)).trans digit) ad
  have mb' := toDecode mb
  have fb := keep (by omega) mb' (keep (by omega) (equal_frame pa.mem) init)
  have epi : emit (side sg)=WidthRoute.base sg+240 := by cases sg <;> rfl
  let w := b.getReg .x12
  obtain ⟨nc,z,cc,C,zp,zx,rz,mz,_,ez⟩ := emitter fs.length 7 w b (by decide) (by omega)
    (index_ok fb) (bp.trans epi) (bx.trans ((pa.reg .x20 (by decide) (by decide)).trans idx)) rfl bn
  have ow : bits 7 w = WidthFlags.owner (bgsUnrank r) := congrArg List.ofFn (funext bw)
  rw [ow] at ez
  have len : (WidthFlags.owner (bgsUnrank r)).length=7 := List.length_ofFn
  have zf := add (by rw [len];omega) fb ez
  rw [br,(by cases sg <;> rfl : (start (side sg)+148#64 &&& ~~~1#64)=start (side sg)+148#64)] at zp
  have rz' := ((pa.frame trivial).trans (c:=clob) rb (by simp) (by simp)).trans (c:=clob) rz (by simp) (by decide)
  have zm := ((equal_frame (rs:=routeMem) pa.mem).trans (decodeFrame mb')).trans (emitFrame mz)
  have zd := digits_frame mz bd
  have gate : Ready .gate l z := (rz' .x8 (by decide)).trans row
  obtain ⟨nd,d,dd,D,pd⟩ := execute sg .gate l z zp gate
  have df := keep (by simp only [List.length_append,len];omega) (equal_frame pd.mem) zf
  have rd := rz'.trans (c:=clob) (pd.frame gate) (by simp) (by simp)
  have md := zm.trans (equal_frame pd.mem)
  have ddig := digits_frame (equal_frame pd.mem) zd
  by_cases final : l.val=0
  · have dpc : d.pc=WidthRoute.base sg+240 := by simpa only [dst,if_pos final,epi] using pd.pc
    have dx : d.getReg .x10=BitVec.ofNat 64 (fs.length+7) := (pd.reg .x10 (by decide) (by decide)).trans zx
    have dw : d.getReg .x12=21#64 := by simpa only [expect,if_pos final,E.eval] using pd.reg .x12 (by decide) (by decide)
    have dn : d.getReg .x29=6#64 := by simpa only [expect,if_pos final,E.eval] using pd.reg .x29 (by decide) (by decide)
    have d1 : d.getReg .x1=start (side sg)+164#64 := by simpa only [expect,if_pos final,E.eval] using pd.reg .x1 (by decide) (by decide)
    have count : (fs++WidthFlags.owner (bgsUnrank r)).length=fs.length+7 := by rw [List.length_append,len]
    obtain ⟨ne,e,eb,E,ep,_,re,me,_,ee⟩ := emitter (fs.length+7) 6 21#64 d (by decide) (by omega) (count ▸ index_ok df) dpc dx dw dn
    rw [d1,(by cases sg <;> rfl : (start (side sg)+164#64 &&& ~~~1#64)=start (side sg)+164#64)] at ep
    have eqauth : bits 6 21#64=WidthFlags.auth 6 := by decide
    rw [eqauth,←count] at ee
    have ef := add (by rw [count];change _+6≤184;omega) df ee
    obtain ⟨nf,t,fb',F,pf⟩ := execute sg .finish l e ep trivial
    refine ⟨_,_,t,?_,?_,(((((A.trans B).trans C).trans D).trans E).trans F),pf.pc,
      (rd.trans (c:=clob) re (by simp) (by decide)).trans (pf.frame trivial) (by simp) (by simp),
      (md.trans (emitFrame me)).trans (equal_frame pf.mem),digits_frame (equal_frame pf.mem) (digits_frame me ddig),?_⟩
    · omega
    · omega
    have tf := keep (by rw [List.length_append,count];change _+6≤184;omega) (equal_frame pf.mem) ef
    simpa only [suffix,if_pos final,List.append_assoc] using tf
  · refine ⟨_,_,d,by omega,by omega,((A.trans B).trans C).trans D,?_,rd,md,ddig,?_⟩
    · simpa only [dst,if_neg final] using pd.pc
    · simpa only [suffix,if_neg final,List.append_nil] using df

end ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthForestRouted.routed_bgs
