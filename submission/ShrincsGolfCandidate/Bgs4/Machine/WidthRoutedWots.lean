import ShrincsGolfCandidate.Bgs4.Machine.WidthRoutePrefix
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook CodebookHelpers TablesAndCtrs Images
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def bits (n : Nat) (w : Word) : List Bool := List.ofFn fun i : Fin n => w.getLsbD i.val
abbrev emitClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x29,.x31]
abbrev emitMem : List (Nat × Nat) := [(3040,3064),(0x20000,0x200d8)]
abbrev routeMem := decodeWotsMem ++ emitMem

abbrev Effect := MachineState → Nat → List Bool → MachineState → Prop

/-- Interface shared by the two physical emitters. A signer has cursor constantly zero. -/
def Emitter (sg : Bool) (cur : MachineState → Nat) (effect : Effect) : Prop :=
  ∀ (i n : Nat) (w : Word) (s : MachineState),
    (0 < n) → (i + n ≤ 184) → (cur s ≤ i) → (s.pc = base sg + 240) →
    s.getReg .x10=BitVec.ofNat 64 i → s.getReg .x12=w → s.getReg .x29=BitVec.ofNat 64 n →
    ∃ k t,k≤32*n ∧ Steps (image sg) s k k t ∧ t.pc=s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10=BitVec.ofNat 64 (i+n) ∧ RegsPreserved emitClob s t ∧
      MemEqOutside emitMem s t ∧ (cur t ≤ i + n) ∧ effect s i (bits n w) t

def Routed (l : Layer) (ans : BitVec 256) (effect : Effect) (s t : MachineState) : Prop :=
  match WidthBook.decode l.val ans with
  | none => t.getReg .x10=0#64 ∧ MemEqOutside decodeWotsMem s t
  | some v =>
    t.getReg .x10=1#64 ∧ Digits l v t ∧
    ∃ a b c d,MemEqOutside decodeWotsMem s a ∧ effect a (htSigBase l.val) (WidthFlags.chains l.val v) b ∧
      (∀ x,c.getMem x=b.getMem x) ∧ effect c (htSigBase l.val+htL l.val) (WidthFlags.auth (htHeight l.val)) d ∧
      ∀ x,t.getMem x=d.getMem x

private theorem authBits : ∀ l : Layer,bits (htHeight l.val) 341#64=WidthFlags.auth (htHeight l.val) := by decide

private theorem keep_digits {l : Layer} {v : WotsDigits} {s t : MachineState}
    (m : MemEqOutside emitMem s t) (d : Digits l v s) : Digits l v t := by
  intro i
  have bound := htL_le_23 l.val
  have small : (WidthDigitScan.ptr i.val).toNat=0x1300+i.val := by
    simp only [WidthDigitScan.ptr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [m.getByte (by decide) _ (by intro r hr; simp only [emitMem,List.mem_cons] at hr
                                  rcases hr with rfl|rfl|h <;> first | contradiction | skip
                                  all_goals rw [small] <;> dsimp <;> omega)]
  exact d i

private theorem unchanged_digits {l : Layer} {v : WotsDigits} {s t : MachineState}
    (m : ∀ x,t.getMem x=s.getMem x) (d : Digits l v s) : Digits l v t := by
  intro i;rw [MachineState.getByte,m];exact d i

private theorem decodeFrame {s t : MachineState} (h : MemEqOutside decodeWotsMem s t) :
    MemEqOutside routeMem s t := fun a ha => h a (fun r hr => ha r (List.mem_append_left _ hr))

private theorem emitFrame {s t : MachineState} (h : MemEqOutside emitMem s t) :
    MemEqOutside routeMem s t := fun a ha => h a (fun r hr => ha r (List.mem_append_right _ hr))

/-- The actual WOTS decode call, filter, and both subsequences of public width flags. -/
theorem routed_wots (sg : Bool) (cur : MachineState → Nat) (effect : Effect)
    (cur_mem : ∀ s t : MachineState,t.getMem 0x20020#64=s.getMem 0x20020#64 → cur t=cur s)
    (emitter : Emitter sg cur effect) (l : Layer) (ans : BitVec 256) (s : MachineState)
    (pc : s.pc=back sg-4) (arg : s.getReg .x10=BitVec.ofNat 64 l.val)
    (gp : s.getReg .x3=BitVec.ofNat 64 l.val) (params : HtParamsTableAt s)
    (a0 : s.getMem ADDR_HOUT=ans.extractLsb' 0 64) (a1 : s.getMem (ADDR_HOUT+8#64)=ans.extractLsb' 64 64)
    (cursor_ok : cur s≤htSigBase l.val) :
    ∃ k c t,k≤1650 ∧ c≤1790 ∧ Steps (image sg) s k c t ∧ t.pc=back sg ∧
      RegsPreserved routeClob s t ∧ MemEqOutside routeMem s t ∧ Routed l ans effect s t := by
  obtain ⟨n,c,u,nb,cb,P,regs,mem,pz⟩ := before_emit sg l ans s pc arg gp params a0 a1
  cases hv : WidthBook.decode l.val ans with
  | none =>
    simp only [PrefixResult,hv] at pz
    exact ⟨_,_,u,by omega,by omega,P,pz.1,regs,decodeFrame mem,by simpa only [Routed,hv] using And.intro pz.2 mem⟩
  | some v =>
    simp only [PrefixResult,hv] at pz
    obtain ⟨up,ux,ul,ub,ud⟩ := pz
    have sums : htSigBase l.val+htL l.val+htHeight l.val≤184 :=
      (by decide : ∀ j : Layer,htSigBase j.val+htL j.val+htHeight j.val≤184) l
    have sizes : htL l.val+htHeight l.val≤33 :=
      (by decide : ∀ j : Layer,htL j.val+htHeight j.val≤33) l
    have pos : 0<htL l.val ∧ 0<htHeight l.val := (by decide : ∀ j : Layer,0<htL j.val ∧ 0<htHeight j.val) l
    obtain ⟨ka,a,kab,A,pa⟩ := execute sg .emit l u up trivial
    have mA : MemEqOutside decodeWotsMem s a := fun x h => (pa.mem x).trans (mem x h)
    have cu : cur a≤htSigBase l.val := (cur_mem s a (mA _ (by decide))) ▸ cursor_ok
    let mask := u.getReg .x12
    have aw : a.getReg .x12=mask := pa.reg .x12 (by decide) (by decide)
    obtain ⟨kb,b,kbb,B,bp,bx,br,bm,bc,be⟩ := emitter _ _ mask a pos.1 (by omega) cu pa.pc
      ((pa.reg .x10 (by decide) (by decide)).trans ux) aw ((pa.reg .x29 (by decide) (by decide)).trans ul)
    have ba : a.getReg .x1=base sg+184 := pa.reg .x1 (by decide) (by decide)
    rw [ba, (by cases sg <;> decide : (base sg+184) &&& ~~~1#64=base sg+184)] at bp
    have rA := regs.trans (c:=routeClob) (pa.frame trivial) (by simp) (by simp)
    have rB := rA.trans (c:=routeClob) br (by simp) (by decide)
    have bg : Ready .auth l b := (rB .x3 (by decide)).trans gp
    obtain ⟨kc,x,kcb,C,px⟩ := execute sg .auth l b bp bg
    have cc : cur x≤htSigBase l.val+htL l.val := (cur_mem b x (px.mem _)) ▸ bc
    obtain ⟨kd,d,kdb,D,dp,_,dr,dm,_,de⟩ := emitter _ _ 341#64 x pos.2 sums cc px.pc
      ((px.reg .x10 (by decide) (by decide)).trans bx) (px.reg .x12 (by decide) (by decide)) (px.reg .x29 (by decide) (by decide))
    have da : x.getReg .x1=base sg+216 := px.reg .x1 (by decide) (by decide)
    rw [da, (by cases sg <;> decide : (base sg+216) &&& ~~~1#64=base sg+216)] at dp
    obtain ⟨ke,e,keb,E,pe⟩ := execute sg .finish l d dp trivial
    have rC := rB.trans (c:=routeClob) (px.frame bg) (by simp) (by simp)
    have rD := rC.trans (c:=routeClob) dr (by simp) (by decide)
    have mB := (decodeFrame mA).trans (emitFrame bm)
    have mC : MemEqOutside routeMem s x := fun a h => (px.mem a).trans (mB a h)
    have mD := mC.trans (emitFrame dm)
    refine ⟨_,_,e,?_,?_,((((P.trans A).trans B).trans C).trans D).trans E,pe.pc,rD.trans (pe.frame trivial) (by simp) (by simp),
      fun a h => (pe.mem a).trans (mD a h),?_⟩
    · omega
    · omega
    simp only [Routed,hv]
    have dig := unchanged_digits pe.mem (keep_digits dm (unchanged_digits px.mem (keep_digits bm (unchanged_digits pa.mem ud))))
    have hdec : decodeWots l.val ans=some v := by
      have ex := (Option.filter_eq_some_iff.mp (show (decodeWots l.val ans).filter _=some v from hv)).1
      exact ex
    have maskEq : bits (htL l.val) mask=WidthFlags.chains l.val v := by
      rw [←WidthNativeFlags.chains_eq l.isLt hdec]
      exact congrArg List.ofFn (funext ub)
    rw [maskEq] at be
    rw [authBits] at de
    exact ⟨pe.reg .x10 (by decide) (by decide),dig,a,b,x,d,mA,be,px.mem,de,pe.mem⟩

#print axioms routed_wots
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
