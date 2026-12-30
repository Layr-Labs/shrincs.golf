import ShrincsGolfCandidate.Match.Machine.KgWalk
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
set_option debug.skipKernelTC true
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
abbrev mS (k n:Nat):List (BitVec 32):=(CODE_ms_search.drop k).take n
theorem msub (k n:Nat) (h:k+n ≤ 279:=by decide):CodeAt s54KgImage (ad MB k) (mS k n) :=
 CodeAt.sub codeAt_ms_search k n (by simpa [CODE_ms_search] using h)
structure Sp (n c p:Nat) (cl:List Reg) (s t:MachineState):Prop where
 run:SafeSteps s54KgImage s n c t
 pc:t.pc=ad MB p
 regs:RegsPreserved cl s t
theorem Sp.keep {n c p:Nat} {cl:List Reg} {s t:MachineState} (h:Sp n c p cl s t) (r:Reg)
    (hr:r ∉ cl:=by decide):t.getReg r=s.getReg r:=h.regs r hr
abbrev OK (a:Word):Prop:=ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid a 8=true
theorem shN (k:Nat) (h:k < 64:=by decide):((W64 k:Word).toNat % 64)=k:=by
 rw [BVO];om
shrincs_block kPA:=rawRun {} (mS 51 3) 0x1000#64 3
shrincs_block kPH:=rawRun {} (mS 54 1) 0x1000#64 9
shrincs_block kPI:=rawRun {} (mS 55 2) 0x1000#64 2
shrincs_block kPR:=rawRun {} (mS 58 11) 0x1000#64 19
shrincs_block kPK:=rawRun { noAlias:=true } (mS 69 6) 0x1000#64 6
shrincs_block kPE:=rawRun {} (mS 75 3) 0x1000#64 9
theorem pA (s:MachineState) (hpc:s.pc=ad MB 51) :
    ∃ t,Sp 3 3 54 [.x8,.x9,.x27] s t /\ t.getReg .x9=s.getReg .x2+144#64 /\
     t.getReg .x8=2#64 /\ t.getReg .x27=2#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPA rfl (msub 51 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kPA.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem pH (s:MachineState) (hpc:s.pc=ad MB 54) :
    ∃ t,Sp 1 1 (if s.getReg .x8=s.getReg .x27 then 55 else 57) [] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPH rfl (msub 54 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kPH.res,E.eval];exact pcF (by sr_c) rfl rfl
theorem pI (s:MachineState) (hpc:s.pc=ad MB 55) :
    ∃ t,Sp 2 2 57 [.x9,.x27] s t /\ t.getReg .x27=s.getReg .x27 <<< 1 /\
     t.getReg .x9=s.getReg .x9+64#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPI rfl (msub 55 2) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kPI.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem pR (s:MachineState) (hpc:s.pc=ad MB 58)
    (h0:OK (s.getReg .x19+s.getReg .x8 <<< 5+24#64))
    (h1:OK (s.getReg .x13+s.getMem (s.getReg .x19+s.getReg .x8 <<< 5+24#64)*s.getReg .x18))
    (h2:OK (s.getReg .x13+s.getMem (s.getReg .x19+s.getReg .x8 <<< 5+24#64)*s.getReg .x18+8#64))
    (h3:OK (s.getReg .x19+s.getReg .x8 <<< 5))
    (h4:OK (s.getReg .x19+s.getReg .x8 <<< 5+8#64))
    (h5:OK (s.getReg .x19+s.getReg .x8 <<< 5+16#64)) :
    ∃ t,Sp 11 14 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 69 else 75)
        [.x5,.x7,.x14,.x15,.x28,.x31] s t /\
     t.getReg .x28=s.getReg .x13+s.getMem (s.getReg .x19+s.getReg .x8 <<< 5+24#64)*s.getReg .x18 /\
     ∀ a,t.getMem a=if a=s.getReg .x19+s.getReg .x8 <<< 5+16#64 then 0#64
      else if a=s.getReg .x19+s.getReg .x8 <<< 5+8#64 then
       s.getMem (s.getReg .x13+s.getMem (s.getReg .x19+s.getReg .x8 <<< 5+24#64)*s.getReg .x18+8#64)
      else if a=s.getReg .x19+s.getReg .x8 <<< 5 then
       s.getMem (s.getReg .x13+s.getMem (s.getReg .x19+s.getReg .x8 <<< 5+24#64)*s.getReg .x18)
      else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPR rfl (msub 58 11) s hpc (by
     simp only [Result.obligsSafe,kPR.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ,shN 5]
     exact ⟨h5,h4,h3,h2,h1,h0⟩),?_,SymState.regsPreserved rfl s _⟩,(rfl),
  fun a => by simp only [SGM,kPR.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ,shN 5] <;> rfl⟩
 rw [SPC];dsimp only [kPR.res,E.eval];exact pcF (by sr_c) rfl rfl
theorem hu_lt (w:Word) (k:Nat):((UnOp.ld LoadKind.hu k).eval w).toNat < 2 ^ 16:=by
 show ((extractHalfword w (k / 2)).zeroExtend 64).toNat < 2 ^ 16
 rw [extractHalfword_zeroExtend_toNat];exact Nat.mod_lt _ (by dc)
theorem pK (s:MachineState) (hpc:s.pc=ad MB 69)
    (h0:OK (s.getReg .x19+s.getReg .x8 <<< 6+56#64)) (h1:OK (s.getReg .x19+s.getReg .x8 <<< 6+24#64))
    (h2:s.getReg .x28+16#64 ≠ s.getReg .x19+s.getReg .x8 <<< 6+24#64)
    (h3:ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x28+18#64) 2=true)
    (h4:(s.getReg .x28).toNat % 8=0)
    (h5:ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x28+16#64) 2=true) :
    ∃ t,Sp 6 6 75 [.x5,.x6] s t /\ ∃ v0 v1:Word,v0.toNat < 2 ^ 16 /\ v1.toNat < 2 ^ 16 /\
     ∀ a,t.getMem a=if a=s.getReg .x19+s.getReg .x8 <<< 6+56#64 then v1
      else if a=s.getReg .x19+s.getReg .x8 <<< 6+24#64 then v0 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPK rfl (msub 69 6) s hpc (by
     simp only [Result.obligsSafe,kPK.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ,shN 6]
     exact ⟨h0,h2,h3,h1,h4,h5⟩),?_,SymState.regsPreserved rfl s _⟩,
  _,_,hu_lt (s.getMem (s.getReg .x28+16#64)) 0,hu_lt (s.getMem (s.getReg .x28+16#64)) 2,fun a => ?_⟩
 · rw [SPC];dsimp only [kPK.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGM,kPK.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ,shN 6]
theorem pE (s:MachineState) (hpc:s.pc=ad MB 75) :
    ∃ t,Sp 3 3 (if (s.getReg .x8+1#64).toNat < (s.getReg .x20 <<< 1).toNat then 54 else 78) [.x5,.x8] s t /\
     t.getReg .x8=s.getReg .x8+1#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kPE rfl (msub 75 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kPE.res,E.eval,BinOp.eval];exact pcT (by rw [shN 1];exact cU _ _) rfl rfl
theorem callBase {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21}
    (hw:mS k 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=S54_PC_ms_base) (s:MachineState) (hpc:s.pc=ad MB k)
    (hok0:OK (s.getReg .x9)) (hok8:OK (s.getReg .x9+8#64)) :
    ∃ t,SafeSteps s54KgImage s 6 9 t /\ t.pc=ad MB (k+1) /\
     t.getReg .x13=s.getMem (s.getReg .x9+8#64)*s.getReg .x8+s.getMem (s.getReg .x9) /\
     RegsPreserved [.x1,.x5,.x6,.x13] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 obtain ⟨u,h1,p1,_,r1,g1,m1⟩:=s54_call_safe (hw ▸ msub k 1 (by om)) hd ht s hpc
 obtain ⟨v,h2,p2,e2,g2,m2⟩:=s54_ms_base_safe u p1 (by rw [g1 _ (by dc)];exact hok0)
  (by rw [g1 _ (by dc)];exact hok8)
 refine ⟨v,h1.trans h2,by rw [p2,r1];unfold ad;rw [BitVec.add_assoc,ad8,Nat.mul_succ],?_,?_,fun a => (m2 a).trans (m1 a)⟩
 · rw [e2,g1 _ (by dc),g1 _ (by dc),m1,m1]
 · exact g1.trans g2 (by simp) (by simp)
abbrev gw (s:MachineState) (a:Nat):Word:=s.getMem (W64 a)
theorem tnat {x:Nat} (h:x < 2 ^ 64):(W64 x).toNat=x:=BVN h
theorem shl_nat (h i k:Nat) (hk:k < 64):W64 h+W64 i <<< k=W64 (h+2 ^ k*i):=by
 apply BVE
 simp only [BVA,BitVec.toNat_shiftLeft,BVO,Nat.shiftLeft_eq]
 rw [Nat.mod_mul_mod,← Nat.add_mod,Nat.mul_comm]
theorem add_nat (a b:Nat):W64 a+W64 b=W64 (a+b):=bv_ofNat_add a b
theorem mul24 (e y:Nat):W64 e+W64 y*24#64=W64 (e+24*y):=by
 apply BVE
 simp only [BVA,BitVec.toNat_mul,BVO]
 rw [show (24:Nat) % 2 ^ 64=24 from rfl,Nat.mod_mul_mod,← Nat.add_mod,Nat.mul_comm]
theorem ofNat_inj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64):(W64 a=W64 b) <-> a=b :=
 ⟨fun h => by have:=congrArg BitVec.toNat h;rwa [tnat ha,tnat hb] at this,fun h => by rw [h]⟩
theorem okW {a:Nat} (h8:a % 8=0) (h:a+8 ≤ VM_LO):OK (W64 a):=ok_lo h8 h
theorem rowT {s:MachineState} {nds:List (List Node)} (ht:S54MsTabAt s 0xfffd30#64) {i k:Nat} (h1:1 ≤ i) (hi:i < 824)
    (hk:k < 8) :
    s.getMem (W64 ((s54T nds).row i+8*k))=s54W i.log2 k:=by
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have e:=ht (8*i.log2+k) (by om)
 rw [show (0xfffd30#64:Word)+W64 (8*(8*i.log2+k)) =
     W64 ((s54T nds).row i+8*k) by
  rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,bv_ofNat_add]
  unfold Tab.row;congr 1;simp only [s54T,KG_SP69];om] at e
 rw [e];unfold s54W;congr 1
theorem s54T_w01 (nds:List (List Node)) (d:Nat) (j:Nat) (hj:j ≠ 6):(s54T nds).w d j=s54W d j:=by
 simp only [s54T];rw [if_neg (by om)]
theorem ebT {s:MachineState} {nds:List (List Node)} (ht:S54MsTabAt s 0xfffd30#64) {i:Nat} (hi:(s54T nds).Nd i) :
    s.getMem (W64 ((s54T nds).row i)+8#64)*W64 i+s.getMem (W64 ((s54T nds).row i)) =
     W64 ((s54T nds).eb i):=by
 obtain ⟨i1,i2⟩:=hi
 have h1:=rowT (nds:=nds) ht (i:=i) (k:=1) (by om) (by change i < 2*412 at i2;om) (by dc)
 have h0:=rowT (nds:=nds) ht (i:=i) (k:=0) (by om) (by change i < 2*412 at i2;om) (by dc)
 rw [show (8#64:Word)=W64 8 from rfl,add_nat,h1]
 rw [show (s54T nds).row i+8*0=(s54T nds).row i by om] at h0
 rw [h0,← s54T_w01 nds _ 1 (by dc),← s54T_w01 nds _ 0 (by dc)]
 exact (s54_eb_ok nds ⟨i1,i2⟩).1
abbrev pkCl:List Reg:=[.x1,.x5,.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x27,.x28,.x31]
structure PK0 (nds:List (List Node)) (x1 x2:Nat) (e2 e3:PEnt) (s:MachineState):Prop where
 s19:s.getReg .x19=0x50000#64
 s20:s.getReg .x20=412#64
 s18:s.getReg .x18=24#64
 tab:S54MsTabAt s 0xfffd30#64
 en2:EntAt s ((s54T nds).eb 2) x1 e2
 en3:EntAt s ((s54T nds).eb 3) x2 e3
 b2:x1 < (s54T nds).room 2
 b3:x2 < (s54T nds).room 3
structure PL (nds:List (List Node)) (x1 x2:Nat) (e2 e3:PEnt) (s u:MachineState) (i:Nat):Prop where
 pc:u.pc=ad MB (if i < 824 then 54 else 78)
 r8:u.getReg .x8=W64 i
 lv:∃ k,1 ≤ k /\ u.getReg .x27=W64 (2 ^ k) /\ u.getReg .x9=W64 (KG_SP69+64*(k - 1)) /\
  2 ^ (k - 1) < i /\ i ≤ 2 ^ k
 regs:RegsPreserved pkCl s u
 mem:∀ a,a < 2 ^ 64 -> (a < 0x50040 \/ 0x56700 ≤ a) -> gw u a=gw s a
 sl:∀ m,4 ≤ m -> m < 824 -> m / 2 < i -> i ≤ m -> (gw u (0x50000+32*m+24)).toNat < 2 ^ 16
 s2:i ≤ 2 -> gw u 0x50058=W64 x1
 s3:i ≤ 3 -> gw u 0x50078=W64 x2
 r2:2 < i -> gw u 0x50040=nodeLo0 e2.v /\ gw u 0x50048=nodeLo1 e2.v
 r3:3 < i -> gw u 0x50060=nodeLo0 e3.v /\ gw u 0x50068=nodeLo1 e3.v
theorem room_lt (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i):(s54T nds).room i < 2 ^ 16:=by
 have:=(s54_room_le nds hi).1;om
theorem pk_head {nds:List (List Node)} {x1 x2:Nat} {e2 e3:PEnt} {s u:MachineState} {i:Nat}
    (I:PL nds x1 x2 e2 e3 s u i) (i2:2 ≤ i) (i3:i < 824) :
    ∃ v n,n ≤ 3 /\ Sp n n 57 [.x9,.x27] u v /\ v.getReg .x9=W64 ((s54T nds).row i) /\ (∀ a,v.getMem a=u.getMem a) /\
     ∃ k,1 ≤ k /\ v.getReg .x27=W64 (2 ^ k) /\ 2 ^ (k - 1) < i+1 /\ i+1 ≤ 2 ^ k /\
      (i+1 ≤ 2 ^ k -> v.getReg .x9=W64 (KG_SP69+64*(k - 1))):=by
 obtain ⟨k,k1,h27,h9,hk1,hk2⟩:=I.lv
 have pc0:u.pc=ad MB 54:=by rw [I.pc,if_pos i3]
 obtain ⟨u1,H1,m1⟩:=pH u pc0
 have kk:k ≤ 10:=by
  by_contra h
  have:2 ^ 10 ≤ 2 ^ (k - 1):=Nat.pow_le_pow_right (by dc) (by om)
  om
 have p64:2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by dc) (by om)
 have row:∀ l,i.log2=l -> (s54T nds).row i=KG_SP69+64*l:=fun l h => by
  unfold Tab.row;rw [h];rfl
 by_cases hi:i=2 ^ k
 · rw [if_pos (by rw [I.r8,h27,hi])] at H1
   have H1':Sp 1 1 55 [] u u1:=⟨H1.run,H1.pc,H1.regs⟩
   obtain ⟨u2,H2,e27,e9,m2⟩:=pI u1 H1'.pc
   refine ⟨u2,3,le_rfl,⟨H1.run.trans H2.run,H2.pc,H1.regs.trans H2.regs (by simp) (by simp)⟩,?_,fun a => (m2 a).trans (m1 a),k+1,by om,?_,?_,?_,?_⟩
   · rw [e9,H1.regs .x9 (by simp),h9,row k ((Nat.log2_eq_iff (by om)).2 ⟨by om,by rw [Nat.pow_succ];omega⟩)]
     rw [show (64#64:Word)=W64 64 from rfl,add_nat];congr 1
     have:1 ≤ 2 ^ (k - 1):=Nat.one_le_two_pow
     rcases k with _ | k
     · om
     · simp only [Nat.add_sub_cancel];ring
   · rw [e27,H1.regs .x27 (by simp),h27]
     apply BVE
     rw [BitVec.toNat_shiftLeft,tnat p64,tnat (by rw [Nat.pow_succ];om),Nat.shiftLeft_eq,Nat.pow_succ]
     exact NML (by rw [← Nat.pow_succ];exact Nat.pow_lt_pow_right (by dc) (by om))
   · simp only [Nat.add_sub_cancel];om
   · rw [Nat.pow_succ];om
   · intro _
     rw [e9,H1.regs .x9 (by simp),h9,show (64#64:Word)=W64 64 from rfl,add_nat];congr 1
     simp only [Nat.add_sub_cancel]
     rcases k with _ | k
     · om
     · simp only [Nat.add_sub_cancel];ring
 · rw [if_neg (by rw [I.r8,h27,ofNat_inj (by om) p64];exact hi)] at H1
   refine ⟨u1,1,by dc,⟨H1.run,H1.pc,fun r _ => H1.regs r (by simp)⟩,?_,m1,k,k1,(H1.regs .x27 (by simp)).trans h27,by om,by om,
    fun _ => (H1.regs .x9 (by simp)).trans h9⟩
   rw [H1.regs .x9 (by simp),h9,row (k - 1) ((Nat.log2_eq_iff (by om)).2 ⟨by om,by
       rw [show k - 1+1=k by om];omega⟩)]
theorem pk_step {nds:List (List Node)} {x1 x2:Nat} {e2 e3:PEnt} {s u:MachineState} {i:Nat}
    (P:PK0 nds x1 x2 e2 e3 s) (I:PL nds x1 x2 e2 e3 s u i) (i2:2 ≤ i) (i3:i < 824) :
    ∃ v n c,n ≤ 30 /\ SafeSteps s54KgImage u n c v /\ PL nds x1 x2 e2 e3 s v (i+1):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨i2,by change i < 2*412;omega⟩
 obtain ⟨eo,e8,elo,ehi⟩:=s54_eb_ok nds nd
 have rl:=room_lt nds nd
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 obtain ⟨v1,n1,hn1,H1,r9,m1,k,k1,h27,hk1,hk2,h9'⟩:=pk_head I i2 i3
 have k19:∀ {w:MachineState},RegsPreserved pkCl s w -> w.getReg .x19=0x50000#64:=fun g => (g _ (by dc)).trans P.s19
 have k20:∀ {w:MachineState},RegsPreserved pkCl s w -> w.getReg .x20=412#64:=fun g => (g _ (by dc)).trans P.s20
 have k18:∀ {w:MachineState},RegsPreserved pkCl s w -> w.getReg .x18=24#64:=fun g => (g _ (by dc)).trans P.s18
 have G1:RegsPreserved pkCl s v1:=I.regs.trans H1.regs (by simp) (by simp)
 have r8:v1.getReg .x8=W64 i:=(H1.regs .x8 (by simp)).trans I.r8
 obtain ⟨v2,H2,p2,e13,g2,m2⟩:=callBase (k:=57) (w:=0x510000ef#32) (off:=0x510#21) (by dc) (by dc) rfl (by dc) v1 H1.pc
  (by rw [r9];exact ok_hi (by om) (by unfold VM_HI;om) (by om))
  (by rw [r9,show (8#64:Word)=W64 8 from rfl,add_nat];exact ok_hi (by om) (by unfold VM_HI;om) (by om))
 have mu:∀ a,a < 2 ^ 64 -> 0x56700 ≤ a -> gw v1 a=gw s a:=fun a h1 h2 => (m1 _).trans (I.mem a h1 (.inr h2))
 have mU:∀ a,a < 2 ^ 64 -> 0x56700 ≤ a -> u.getMem (W64 a)=s.getMem (W64 a) :=
  fun a h1 h2 => I.mem a h1 (.inr h2)
 rw [r9,r8,m1,m1,mU _ (by om) (by om)] at e13
 rw [show (8#64:Word)=W64 8 from rfl,add_nat,mU _ (by om) (by om),← add_nat,
  show (W64 8:Word)=8#64 from rfl,ebT P.tab nd] at e13
 obtain ⟨y,hy,yl,y2,y3⟩:∃ y,gw u (0x50000+32*i+24)=W64 y /\ y < (if i < 4 then (s54T nds).room i else 2 ^ 16) /\
     (i=2 -> y=x1) /\ (i=3 -> y=x2):=by
  by_cases h4:4 ≤ i
  · refine ⟨(gw u (0x50000+32*i+24)).toNat,by simp,?_,fun h => by om,fun h => by omega⟩
    rw [if_neg (by om)];exact I.sl i h4 i3 (by om) le_rfl
  · rcases (by om:i=2 \/ i=3) with rfl | rfl
    · exact ⟨x1,I.s2 le_rfl,by rw [if_pos (by dc)];exact P.b2,fun _ => rfl,by omega⟩
    · exact ⟨x2,I.s3 le_rfl,by rw [if_pos (by dc)];exact P.b3,by om,fun _ => rfl⟩
 have yb:y < 2 ^ 16:=by split_ifs at yl <;> om
 have yr:i < 4 -> y < (s54T nds).room i:=fun h => by rwa [if_pos h] at yl
 have G2:RegsPreserved pkCl s v2:=G1.trans g2 (by simp) (by dc)
 have r8':v2.getReg .x8=W64 i:=(g2 .x8 (by dc)).trans r8
 have hA:v2.getReg .x19+v2.getReg .x8 <<< 5=W64 (0x50000+32*i):=by
  rw [k19 G2,r8'];exact shl_nat 0x50000 i 5 (by dc)
 have hY:v2.getMem (W64 (0x50000+32*i)+24#64)=W64 y:=by
  rw [m2,m1,show (24#64:Word)=W64 24 from rfl,add_nat];exact hy
 have hE:v2.getReg .x13+v2.getMem (v2.getReg .x19+v2.getReg .x8 <<< 5+24#64)*v2.getReg .x18 =
     W64 ((s54T nds).eb i+24*y):=by
  rw [hA,hY,e13,k18 G2];exact mul24 _ _
 have eb2:(s54T nds).eb i+24*y+24 ≤ 0x770000:=by
  have:(s54T nds).eb i ≤ S54_ENT_HI:=by om
  unfold S54_ENT_HI at this;om
 have a8:∀ z,z % 8=0 -> W64 z+8#64=W64 (z+8):=fun z _ => add_nat z 8
 obtain ⟨v3,H3,e28,m3⟩:=pR v2 (by rw [p2])
  (by rw [hA,show (24#64:Word)=W64 24 from rfl,add_nat];exact okW (by om) (by unfold VM_LO;om))
  (by rw [hE];exact okW (by om) (by unfold VM_LO;om))
  (by rw [hE,a8 _ (by om)];exact okW (by om) (by unfold VM_LO;om))
  (by rw [hA];exact okW (by om) (by unfold VM_LO;om))
  (by rw [hA,a8 _ (by om)];exact okW (by om) (by unfold VM_LO;om))
  (by rw [hA,show (16#64:Word)=W64 16 from rfl,add_nat];exact okW (by om) (by unfold VM_LO;om))
 rw [hE] at e28
 rw [hE,hA,a8 _ (by om),a8 _ (by om),show (16#64:Word)=W64 16 from rfl,add_nat] at m3
 have c3:(v2.getReg .x8).toNat < (v2.getReg .x20).toNat <-> i < 412:=by
  rw [r8',k20 G2,tnat (by om)];rfl
 have r8_3:v3.getReg .x8=W64 i:=(H3.keep .x8).trans r8'
 have G3:RegsPreserved pkCl s v3:=G2.trans H3.regs (by dc) (by dc)
 set E:=(s54T nds).eb i+24*y with hEdef
 obtain ⟨v4,n4,hn4,R4,p4,g4,w0,w1,w0l,w1l,m4⟩:∃ v4 n4,n4 ≤ 6 /\ SafeSteps s54KgImage v3 n4 n4 v4 /\ v4.pc=ad MB 75 /\
     RegsPreserved [.x5,.x6] v3 v4 /\ ∃ w0 w1:Word,w0.toNat < 2 ^ 16 /\ w1.toNat < 2 ^ 16 /\
     ∀ a,a < 2 ^ 64 -> gw v4 a=if i < 412 /\ a=0x50000+64*i+56 then w1 else
      if i < 412 /\ a=0x50000+64*i+24 then w0 else gw v3 a:=by
  by_cases ct:i < 412
  · rw [if_pos (c3.2 ct)] at H3
    have hS:v3.getReg .x19+v3.getReg .x8 <<< 6=W64 (0x50000+64*i):=by
     rw [k19 G3,r8_3];exact shl_nat 0x50000 i 6 (by dc)
    obtain ⟨v4,H4,w0,w1,w0l,w1l,m4⟩:=pK v3 H3.pc
     (by rw [hS,show (56#64:Word)=W64 56 from rfl,add_nat];exact okW (by om) (by unfold VM_LO;om))
     (by rw [hS,show (24#64:Word)=W64 24 from rfl,add_nat];exact okW (by om) (by unfold VM_LO;om))
     (by rw [hS,e28,show (24#64:Word)=W64 24 from rfl,show (16#64:Word)=W64 16 from rfl,
         add_nat,add_nat,Ne,ofNat_inj (by om) (by om)];om)
     (by rw [e28,show (18#64:Word)=W64 18 from rfl,add_nat];exact ok_sub_lo (by om) (by unfold VM_LO;om))
     (by rw [e28,tnat (by om)];om)
     (by rw [e28,show (16#64:Word)=W64 16 from rfl,add_nat];exact ok_sub_lo (by om) (by unfold VM_LO;om))
    refine ⟨v4,6,le_rfl,H4.run,H4.pc,H4.regs,w0,w1,w0l,w1l,fun a ha => ?_⟩
    have:=m4 (W64 a)
    rw [hS,show (56#64:Word)=W64 56 from rfl,show (24#64:Word)=W64 24 from rfl,
     add_nat,add_nat] at this
    have q1:(W64 a=W64 (0x50000+64*i+56)) <-> a=0x50000+64*i+56:=ofNat_inj ha (by om)
    have q2:(W64 a=W64 (0x50000+64*i+24)) <-> a=0x50000+64*i+24:=ofNat_inj ha (by om)
    simp only [q1,q2] at this
    simp only [gw,this,ct,true_and]
  · rw [if_neg (fun h => ct (c3.1 h))] at H3
    exact ⟨v3,0,by dc,SafeSteps.refl _,H3.pc,fun _ _ => rfl,0#64,0#64,by dc,by dc,fun a _ => by simp [ct]⟩
 have r8_4:v4.getReg .x8=W64 i:=(g4 .x8 (by dc)).trans r8_3
 have G4:RegsPreserved pkCl s v4:=G3.trans g4 (by dc) (by dc)
 obtain ⟨v5,H5,e8',m5⟩:=pE v4 p4
 have G5:RegsPreserved pkCl s v5:=G4.trans H5.regs (by dc) (by dc)
 have M3:∀ a,a < 2 ^ 64 -> gw v3 a=if a=0x50000+32*i+16 then 0#64 else if a=0x50000+32*i+8 then gw s (E+8)
     else if a=0x50000+32*i then gw s E else gw u a:=fun a ha => by
  have:=m3 (W64 a)
  have q1:(W64 a=W64 (0x50000+32*i+16)) <-> a=0x50000+32*i+16:=ofNat_inj ha (by om)
  have q2:(W64 a=W64 (0x50000+32*i+8)) <-> a=0x50000+32*i+8:=ofNat_inj ha (by om)
  have q3:(W64 a=W64 (0x50000+32*i)) <-> a=0x50000+32*i:=ofNat_inj ha (by om)
  simp only [q1,q2,q3,m2,m1,mU _ (by om:E+8 < 2 ^ 64) (by om),mU _ (by om:E < 2 ^ 64) (by om)] at this
  exact this
 have M5:∀ a,a < 2 ^ 64 -> gw v5 a=if i < 412 /\ a=0x50000+64*i+56 then w1 else
     if i < 412 /\ a=0x50000+64*i+24 then w0 else
     if a=0x50000+32*i+16 then 0#64 else if a=0x50000+32*i+8 then gw s (E+8)
     else if a=0x50000+32*i then gw s E else gw u a:=fun a ha => by
  rw [show gw v5 a=gw v4 a from m5 _,m4 a ha,M3 a ha]
 have hpc:v5.pc=ad MB (if i+1 < 824 then 54 else 78):=by
  rw [H5.pc];congr 1
  have:(v4.getReg .x8+1#64).toNat < (v4.getReg .x20 <<< 1).toNat <-> i+1 < 824:=by
   rw [r8_4,k20 G4,show (1#64:Word)=W64 1 from rfl,add_nat,tnat (by om)];rfl
  by_cases h:i+1 < 824
  · rw [if_pos (this.2 h),if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')),if_neg h]
 have r27:v5.getReg .x27=v1.getReg .x27:=by
  rw [H5.keep .x27,g4 .x27 (by dc),H3.keep .x27,g2 .x27 (by dc)]
 have r9':v5.getReg .x9=v1.getReg .x9:=by
  rw [H5.keep .x9,g4 .x9 (by dc),H3.keep .x9,g2 .x9 (by dc)]
 have en2:=P.en2.1
 have en3:=P.en3.1
 have b2:=P.b2
 have b3:=P.b3
 have r2r:(s54T nds).room 2 ≤ 22528:=(s54_room_le nds ⟨le_rfl,by change 2 < 2*412;decide⟩).1
 have r3r:(s54T nds).room 3 ≤ 22528:=(s54_room_le nds ⟨by dc,by change 3 < 2*412;decide⟩).1
 obtain ⟨_,_,el2,eh2⟩:=s54_eb_ok nds (i:=2) ⟨le_rfl,by change 2 < 2*412;decide⟩
 obtain ⟨_,_,el3,eh3⟩:=s54_eb_ok nds (i:=3) ⟨by dc,by change 3 < 2*412;decide⟩
 refine ⟨v5,n1+6+11+n4+3,n1+9+14+n4+3,by om,
  (((H1.run.trans H2).trans H3.run).trans R4).trans H5.run,⟨hpc,?_,⟨k,k1,r27.trans h27,r9'.trans (h9' hk2),hk1,hk2⟩,G5,
  fun a ha hout => ?_,fun m m4' m8 mi im => ?_,fun h => by om,fun h => ?_,fun h => ?_,fun h => ?_⟩⟩
 · rw [e8',r8_4,show (1#64:Word)=W64 1 from rfl,add_nat]
 · rw [M5 a ha,if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)]
   exact I.mem a ha hout
 · rw [M5 _ (by om)]
   by_cases hm:m / 2 < i
   · rw [if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)]
     exact I.sl m m4' m8 hm (by om)
   · have:m=2*i \/ m=2*i+1:=by om
     rcases this with rfl | rfl
     · rw [if_neg (by om),if_pos (by om)];exact w0l
     · rw [if_pos (by om)];exact w1l
 · have:i=2:=by om
   subst this
   rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)]
   exact I.s3 (by om)
 · by_cases h2:i=2
   · subst h2
     have yy:=y2 rfl
     subst yy
     refine ⟨?_,?_⟩
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_pos (by om)]
       exact en2.1
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_pos (by om)]
       exact en2.2.1
   · obtain ⟨q1,q2⟩:=I.r2 (by om)
     refine ⟨?_,?_⟩
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)];exact q1
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)];exact q2
 · by_cases h3:i=3
   · subst h3
     have yy:=y3 rfl
     subst yy
     refine ⟨?_,?_⟩
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_pos (by om)]
       exact en3.1
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_pos (by om)]
       exact en3.2.1
   · obtain ⟨q1,q2⟩:=I.r3 (by om)
     refine ⟨?_,?_⟩
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)];exact q1
     · rw [M5 _ (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om),if_neg (by om)];exact q2
theorem pk_loop {nds:List (List Node)} {x1 x2:Nat} {e2 e3:PEnt} {s:MachineState} (P:PK0 nds x1 x2 e2 e3 s) :
    ∀ (N i:Nat) (u:MachineState),i+N=824 -> 2 ≤ i -> PL nds x1 x2 e2 e3 s u i ->
     ∃ v n c,n ≤ 30*N /\ SafeSteps s54KgImage u n c v /\ PL nds x1 x2 e2 e3 s v 824
 | 0,i,u,h,_,I => ⟨u,0,0,le_rfl,SafeSteps.refl _,by rw [show i=824 by om] at I;exact I⟩
 | N+1,i,u,h,i2,I => by
  obtain ⟨v,n,c,hn,R,I'⟩:=pk_step P I i2 (by om)
  obtain ⟨w,n',c',hn',R',I''⟩:=pk_loop P N (i+1) v (by om) (by om) I'
  exact ⟨w,n+n',c+c',by om,R.trans R',I''⟩
theorem pickS {nds:List (List Node)} {x1 x2:Nat} {e2 e3:PEnt} {s:MachineState} (P:PK0 nds x1 x2 e2 e3 s)
    (hpc:s.pc=ad MB 51) (hsp:s.getReg .x2=W64 S54_SP_F)
    (h2:gw s 0x50058=W64 x1) (h3:gw s 0x50078=W64 x2) :
    ∃ t n c,n ≤ 25000 /\ SafeSteps s54KgImage s n c t /\ t.pc=S54_PC_kg_finish /\ RegsPreserved pkCl s t /\
     (∀ a,a < 2 ^ 64 -> (a < 0x50040 \/ 0x56700 ≤ a) -> gw t a=gw s a) /\
     gw t 0x50040=nodeLo0 e2.v /\ gw t 0x50048=nodeLo1 e2.v /\
     gw t 0x50060=nodeLo0 e3.v /\ gw t 0x50068=nodeLo1 e3.v:=by
 obtain ⟨u,H,e9,e8,e27,m⟩:=pA s hpc
 have I:PL nds x1 x2 e2 e3 s u 2:=by
  refine ⟨by rw [H.pc];rfl,e8,⟨1,le_rfl,e27,?_,by dc,by decide⟩,fun r hr => H.regs r (fun h => hr (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢;rcases h with rfl | rfl | rfl <;> simp)),
   fun a _ _ => m _,fun m hm _ h _ => by om,fun _ => (m _).trans h2,fun _ => (m _).trans h3,fun h => by om,fun h => by omega⟩
  rw [e9,hsp];rfl
 obtain ⟨v,n,c,hn,R,I'⟩:=pk_loop P 822 2 u rfl le_rfl I
 have pc78:v.pc=ad MB 78:=by rw [I'.pc];rfl
 obtain ⟨w,Rw,pw,rw',mw⟩:=s54_jmp_safe (off:=0x324#21) (tgt:=S54_PC_kg_finish) (CodeAt.sub codeAt_ms_search 78 1 (by dc)) rfl (by dc) v pc78
 obtain ⟨a1,a2⟩:=I'.r2 (by dc)
 obtain ⟨a3,a4⟩:=I'.r3 (by dc)
 refine ⟨w,3+n+1,3+c+1,by om,(H.run.trans R).trans Rw,pw,fun r hr => (rw' r).trans (I'.regs r hr),
  fun a h1 h2 => (mw _).trans (I'.mem a h1 h2),(mw _).trans a1,(mw _).trans a2,(mw _).trans a3,(mw _).trans a4⟩
shrincs_block kTS:=rawRun {} (mS 36 2) 0x1000#64 2
shrincs_block kTA:=rawRun {} (mS 38 2) 0x1000#64 2
shrincs_block kTH:=rawRun {} (mS 40 1) 0x1000#64 9
shrincs_block kTI:=rawRun {} (mS 41 2) 0x1000#64 2
shrincs_block kTL:=rawRun {} (mS 43 3) 0x1000#64 3
shrincs_block kTB:=rawRun {} (mS 47 1) 0x1000#64 9
shrincs_block kTE:=rawRun {} (mS 48 3) 0x1000#64 9
theorem tS (s:MachineState) (hpc:s.pc=ad MB 36) (h0:OK (s.getReg .x19+88#64)) (h1:OK (s.getReg .x19+120#64)) :
    ∃ t,Sp 2 2 38 [] s t /\ ∀ a,t.getMem a=if a=s.getReg .x19+120#64 then s.getReg .x11
     else if a=s.getReg .x19+88#64 then s.getReg .x10 else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTS rfl (msub 36 2) s hpc (by
     simp only [Result.obligsSafe,kTS.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
     exact ⟨h1,h0⟩),?_,SymState.regsPreserved rfl s _⟩,fun a => ?_⟩
 · rw [SPC];dsimp only [kTS.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGM,kTS.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ] <;> rfl
theorem twA (s:MachineState) (hpc:s.pc=ad MB 38) :
    ∃ t,Sp 2 2 40 [.x8,.x27] s t /\ t.getReg .x8=2#64 /\ t.getReg .x27=2#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTA rfl (msub 38 2) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kTA.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem twH (s:MachineState) (hpc:s.pc=ad MB 40) :
    ∃ t,Sp 1 1 (if s.getReg .x8=s.getReg .x27 then 41 else 43) [] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTH rfl (msub 40 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kTH.res,E.eval];exact pcF (by sr_c) rfl rfl
theorem tI (s:MachineState) (hpc:s.pc=ad MB 41) :
    ∃ t,Sp 2 2 43 [.x9,.x27] s t /\ t.getReg .x27=s.getReg .x27 <<< 1 /\
     t.getReg .x9=s.getReg .x9+64#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTI rfl (msub 41 2) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kTI.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem tL (s:MachineState) (hpc:s.pc=ad MB 43) (h0:OK (s.getReg .x22+s.getReg .x8 <<< 5)) :
    ∃ t,Sp 3 3 46 [.x5,.x25] s t /\ t.getReg .x25=s.getMem (s.getReg .x22+s.getReg .x8 <<< 5) /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTL rfl (msub 43 3) s hpc (by
     simp only [Result.obligsSafe,kTL.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ,shN 5]
     exact h0),?_,SymState.regsPreserved rfl s _⟩,?_,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [kTL.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,kTL.res,RegFile.get,E.eval,BinOp.eval,BVZ,shN 5,memEval,Addr.eval]
theorem twBr (s:MachineState) (hpc:s.pc=ad MB 47) :
    ∃ t,Sp 1 1 (if s.getReg .x17=0#64 then 48 else 79) [] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTB rfl (msub 47 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kTB.res,E.eval];exact pcF (by sr_c) rfl rfl
theorem twE (s:MachineState) (hpc:s.pc=ad MB 48) :
    ∃ t,Sp 3 3 (if (s.getReg .x8+1#64).toNat < (s.getReg .x20 <<< 1).toNat then 40 else 51) [.x5,.x8] s t /\
     t.getReg .x8=s.getReg .x8+1#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kTE rfl (msub 48 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kTE.res,E.eval,BinOp.eval];exact pcT (by rw [shN 1];exact cU _ _) rfl rfl
def Fr (A:Nat -> Prop) (s u:MachineState):Prop:=∀ a,a < 2 ^ 64 -> ¬ A a -> gw u a=gw s a
theorem Fr.trans {A B C:Nat -> Prop} {s t u:MachineState} (h:Fr A s t) (h':Fr B t u) (hA:∀ a,A a -> C a)
    (hB:∀ a,B a -> C a):Fr C s u:=fun a ha hc => (h' a ha fun b => hc (hB a b)).trans (h a ha fun b => hc (hA a b))
theorem Fr.of_eq {A:Nat -> Prop} {s u:MachineState} (h:∀ a,u.getMem a=s.getMem a):Fr A s u:=fun a _ _ => h _
theorem Fr.mono {A B:Nat -> Prop} {s u:MachineState} (h:Fr A s u) (hA:∀ a,A a -> B a):Fr B s u :=
 fun a ha hb => h a ha fun x => hb (hA a x)
def OwnZ (a:Nat):Prop:=(0x110000 ≤ a /\ a < 0x116700) \/ a % 8=0 /\ ((0x190000 ≤ a /\ a < S54_ENT_HI) \/ (S54_TAB_LO ≤ a /\ a < S54_TAB_HI))
def EnvZ (a:Nat):Prop:=(0x1000 ≤ a /\ a < 0x1040) \/ (0x70000 ≤ a /\ a < 0x7ce00) \/ (0xfffd30 ≤ a /\ a < 0xffffb8)
theorem SEnv.fr {nds:List (List Node)} {A:Nat -> Prop} {s u:MachineState} (h:SEnv nds s)
    (hr:∀ r ∈ envRegs,u.getReg r=s.getReg r) (fr:Fr A s u) (hA:∀ a,A a -> ¬ EnvZ a):SEnv nds u :=
 ⟨(hr _ (by dc)).trans h.sp,(hr _ (by dc)).trans h.gp,(hr _ (by dc)).trans h.s2,
  (hr _ (by dc)).trans h.s3,(hr _ (by dc)).trans h.s4,(hr _ (by dc)).trans h.s5,
  (hr _ (by dc)).trans h.s6,(hr _ (by dc)).trans h.s7,
  fun i hi => by
   have e:=h.tab i hi
   rw [show (0xfffd30#64:Word)=W64 0xfffd30 from rfl,add_nat] at e ⊢
   exact (fr _ (by om) fun x => hA _ x (.inr (.inr ⟨by om,by omega⟩))).trans e,
  TipStaged128.frame h.stg fun a h1 h2 _ => fr a (by om) fun x => hA _ x (.inr (.inl ⟨h1,h2⟩)),
  (fr 0x1008 (by dc) fun x => hA _ x (.inl ⟨by dc,by decide⟩)).trans h.z8,
  (fr 0x1030 (by dc) fun x => hA _ x (.inl ⟨by dc,by decide⟩)).trans h.z48,
  (fr 0x1038 (by dc) fun x => hA _ x (.inl ⟨by dc,by decide⟩)).trans h.z56⟩
theorem lazy_fr {nds:List (List Node)} {c:Ctx} {A:Nat -> Prop} {s u:MachineState} (fr:Fr A s u)
    (hA:∀ a,A a -> ¬ OwnZ a) {t:Tr} {i k x rd:Nat} {st:PSt} (f:Fits (s54T nds) c t i k x) (i1:1 ≤ i)
    (it:∀ r,t=.tip r -> 2 ≤ i) (la:S54LazyAt (s54T nds) s t i rd st):S54LazyAt (s54T nds) u t i rd st:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have q:∀ a,OwnZ a -> gw u a=gw s a:=fun a ha => fr a (by unfold OwnZ S54_TAB_HI S54_ENT_HI at ha;om) fun x => hA a x ha
 refine S54LazyAt.mark i1 it la fun j es hj => ?_
 obtain ⟨j1,j2,-⟩:=S54AtE.nd f la hj
 change j < 2*412 at j2
 refine ⟨fun z hz => q _ (.inl ⟨by unfold Tab.sa;om,by unfold Tab.sa;omega⟩),fun hj2 => ?_⟩
 have nd:(s54T nds).Nd j:=⟨hj2,j2⟩
 obtain ⟨rd',N⟩:=S54LazyAt.node (by om) la hj hj2
 have rm:=N.room
 obtain ⟨-,e8,e1,e2⟩:=s54_eb_ok nds nd
 obtain ⟨-,l8,l1,l2⟩:=s54_lb_ok nds nd
 obtain ⟨-,m2,-⟩:=s54_mod_ok nds nd
 refine ⟨fun y hy => ⟨q _ (.inr ⟨by om,.inl ⟨by om,by omega⟩⟩),q _ (.inr ⟨by om,.inl ⟨by om,by omega⟩⟩),
  .inl (q _ (.inr ⟨by om,.inl ⟨by om,by omega⟩⟩))⟩,fun y hy => ?_⟩
 have:(s54T nds).bt j=s54Mod j:=rfl
 exact q _ (.inr ⟨by om,.inr ⟨by om,by omega⟩⟩)
theorem sub_one {i:Nat} (h:1 ≤ i):Sub 1 i:=⟨i.log2,by
 have h1:=Nat.log2_self_le (by om:i ≠ 0)
 have h2:i < 2 ^ (i.log2+1):=Nat.lt_log2_self
 rw [Nat.pow_succ] at h2
 have:=Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i.log2) |>.2 (by om:i < 2*2 ^ i.log2)
 have:=(Nat.le_div_iff_mul_le (Nat.two_pow_pos i.log2)).2 (by om:1*2 ^ i.log2 ≤ i)
 omega⟩
def LvP (u:MachineState) (i:Nat):Prop :=
 ∃ k,1 ≤ k /\ u.getReg .x27=W64 (2 ^ k) /\ u.getReg .x9=W64 (KG_SP69+64*(k - 1)) /\
  2 ^ (k - 1) < i /\ i ≤ 2 ^ k
theorem tw_head {nds:List (List Node)} {u:MachineState} {i:Nat} (hpc:u.pc=ad MB 40)
    (r8:u.getReg .x8=W64 i) (L:LvP u i) (i2:2 ≤ i) (i3:i < 824) :
    ∃ v n,n ≤ 3 /\ Sp n n 43 [.x9,.x27] u v /\ v.getReg .x9=W64 ((s54T nds).row i) /\ (∀ a,v.getMem a=u.getMem a) /\
     ∃ k,1 ≤ k /\ v.getReg .x27=W64 (2 ^ k) /\ 2 ^ (k - 1) < i+1 /\ i+1 ≤ 2 ^ k /\
      v.getReg .x9=W64 (KG_SP69+64*(k - 1)):=by
 obtain ⟨k,k1,h27,h9,hk1,hk2⟩:=L
 obtain ⟨u1,H1,m1⟩:=twH u hpc
 have kk:k ≤ 10:=by
  by_contra h
  have:2 ^ 10 ≤ 2 ^ (k - 1):=Nat.pow_le_pow_right (by dc) (by om)
  om
 have p64:2 ^ k < 2 ^ 64:=Nat.pow_lt_pow_right (by dc) (by om)
 have row:∀ l,i.log2=l -> (s54T nds).row i=KG_SP69+64*l:=fun l h => by
  unfold Tab.row;rw [h];rfl
 by_cases hi:i=2 ^ k
 · rw [if_pos (by rw [r8,h27,hi])] at H1
   have H1':Sp 1 1 41 [] u u1:=⟨H1.run,H1.pc,H1.regs⟩
   obtain ⟨u2,H2,e27,e9,m2⟩:=tI u1 H1'.pc
   have e9':u2.getReg .x9=W64 (KG_SP69+64*k):=by
    rw [e9,H1.regs .x9 (by simp),h9,show (64#64:Word)=W64 64 from rfl,add_nat];congr 1
    rcases k with _ | k
    · om
    · simp only [Nat.add_sub_cancel];ring
   refine ⟨u2,3,le_rfl,⟨H1.run.trans H2.run,H2.pc,H1.regs.trans H2.regs (by simp) (by simp)⟩,?_,fun a => (m2 a).trans (m1 a),k+1,by om,?_,?_,?_,?_⟩
   · rw [e9',row k ((Nat.log2_eq_iff (by om)).2 ⟨by om,by rw [Nat.pow_succ];omega⟩)]
   · rw [e27,H1.regs .x27 (by simp),h27]
     apply BVE
     rw [BitVec.toNat_shiftLeft,tnat p64,tnat (by rw [Nat.pow_succ];om),Nat.shiftLeft_eq,Nat.pow_succ]
     exact NML (by rw [← Nat.pow_succ];exact Nat.pow_lt_pow_right (by dc) (by om))
   · simp only [Nat.add_sub_cancel];om
   · rw [Nat.pow_succ];om
   · rw [e9'];simp only [Nat.add_sub_cancel]
 · rw [if_neg (by rw [r8,h27,ofNat_inj (by om) p64];exact hi)] at H1
   refine ⟨u1,1,by dc,⟨H1.run,H1.pc,fun r _ => H1.regs r (by simp)⟩,?_,m1,k,k1,(H1.regs .x27 (by simp)).trans h27,by om,by om,
    (H1.regs .x9 (by simp)).trans h9⟩
   rw [H1.regs .x9 (by simp),h9,row (k - 1) ((Nat.log2_eq_iff (by om)).2 ⟨by om,by
       rw [show k - 1+1=k by om];omega⟩)]
abbrev twCl:List Reg:=[.x1,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x25,.x27,.x28,
 .x29,.x30,.x31]
def TwS (a:Nat):Prop:=(S54_SP_F+120 ≤ a /\ a < S54_SP_F+128) \/ (0x146000 ≤ a /\ a < 0x172000) \/
 (0x58c000 ≤ a /\ a < 0x5b8000) \/ (0x190000 ≤ a /\ a < S54_ENT_HI /\ a % 8 ≠ 0)
def TwD (a:Nat):Prop:=TwS a \/ (0x190000 ≤ a /\ a < S54_ENT_HI)
theorem clog_le {m:Nat} (h:m ≤ 22528):Nat.clog 2 m*(16*m+21)+36*m+14 ≤ 276*m+329:=by
 have:Nat.clog 2 m ≤ 15:=Nat.clog_le_of_le_pow (by om)
 have:=Nat.mul_le_mul_right (16*m+21) this
 om
theorem tw_row {nds:List (List Node)} {c:Ctx} {β n k0:Nat} {tl tr:Tr} {st:PSt}
    (f:Fits (s54T nds) c (.join β n tl tr) 1 k0 0)
    (sm:∀ j es,S54AtE st 1 j es -> 2 ≤ j -> es.length ≤ Top.cc (s54T nds) j)
    {u:MachineState} {i:Nat} (E:SEnv nds u) (la:S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 st)
    (i2:2 ≤ i) (i3:i < 824) (hpc:u.pc=ad MB 40) (r8:u.getReg .x8=W64 i) (L:LvP u i) :
    ∃ v ns cs,ns ≤ 276*Top.cc (s54T nds) i+400 /\ SafeSteps s54KgImage u ns cs v /\ RegsPreserved twCl u v /\ SEnv nds v /\
     ((v.pc=ad MB (if i+1 < 824 then 40 else 51) /\ v.getReg .x8=W64 (i+1) /\ LvP v (i+1) /\
         Fr TwS u v /\ ∀ es,S54AtE st 1 i es -> (es.map PEnt.v).Nodup) \/
      (v.pc=ad MB 79 /\ S54LazyAt (s54T nds) v (.join β n tl tr) 1 0 st /\ Fr TwD u v /\
       ∃ es,S54AtE st 1 i es /\ ¬ (es.map PEnt.v).Nodup)):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨i2,by change i < 2*412;omega⟩
 obtain ⟨es,he⟩:=S54AtE.ex (j:=i) f la (sub_one (i:=i) (by om)) (by change i < 2*412;om)
 obtain ⟨rd,N⟩:=S54LazyAt.node le_rfl la he i2
 have rm:=N.room
 have rl:=(s54_room_le nds nd).1
 have ccb:=sm i es he i2
 obtain ⟨eo,e8,elo,ehi⟩:=s54_eb_ok nds nd
 have hl:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 obtain ⟨v1,n1,hn1,H1,r9,m1,k,k1,h27,hk1,hk2,h9'⟩:=tw_head (nds:=nds) hpc r8 L i2 i3
 have r8_1:v1.getReg .x8=W64 i:=(H1.regs .x8 (by simp)).trans r8
 have hsa:v1.getReg .x22+v1.getReg .x8 <<< 5=W64 (Tab.sa i):=by
  rw [H1.regs .x22 (by simp),E.s6,r8_1,show (0x110000#64:Word)=W64 0x110000 from rfl,
   shl_nat _ _ 5 (by dc)]
  unfold Tab.sa;congr 1
 obtain ⟨v2,H2,e25,m2⟩:=tL v1 H1.pc (by rw [hsa];exact okW (by unfold Tab.sa;om) (by unfold Tab.sa VM_LO;om))
 rw [hsa,m1,N.cnt] at e25
 obtain ⟨v3,R3,p3,-,x1m,g3,m3⟩:=s54_call_safe (p:=ad MB 46) (tgt:=S54_PC_ms_twins) (w:=0x724000ef#32)
  (off:=0x724#21) ((show mS 46 1=[0x724000ef#32] by dc) ▸ msub 46 1) rfl (by dc) v2 H2.pc
 have mm3:∀ a,v3.getMem a=u.getMem a:=fun a => (m3 a).trans ((m2 a).trans (m1 a))
 have k3:∀ r ∉ [Reg.x1,.x5,.x25,.x9,.x27],v3.getReg r=u.getReg r:=fun r hr => by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
  rw [g3 r (by simp [hr]),H2.regs r (by simp [hr]),H1.regs r (by simp [hr])]
 have sp3:v3.getReg .x2=W64 S54_SP_F:=(k3 _ (by dc)).trans E.sp
 have r9_3:v3.getReg .x9=W64 ((s54T nds).row i):=by
  rw [g3 _ (by dc),H2.regs _ (by dc),r9]
 have r8_3:v3.getReg .x8=W64 i:=(k3 _ (by dc)).trans r8
 have s120:v3.getReg .x2+120#64=W64 (S54_SP_F+120):=by
  rw [sp3,show (120#64:Word)=W64 120 from rfl,add_nat]
 have row8:v3.getReg .x9+8#64=W64 ((s54T nds).row i+8):=by
  rw [r9_3,show (8#64:Word)=W64 8 from rfl,add_nat]
 have ma:(MS_SA:Nat)=0x146000:=rfl
 have mb:(MS_SB:Nat)=0x58c000:=rfl
 obtain ⟨v4,n4,c4,hn4,-,R4,p4,x17,ents,g4,o4⟩:=s54_ms_twins_safe v3 p3 ((s54T nds).eb i) es.length (by om)
  (by rw [s120];exact ok_hi (by unfold S54_SP_F KG_SP69;om) (by unfold S54_SP_F KG_SP69 VM_HI;om) (by unfold S54_SP_F KG_SP69;om))
  (by rw [s120,tnat (by unfold S54_SP_F KG_SP69;om)];unfold S54_SP_F KG_SP69 VM_HI;om)
  (by rw [r9_3];exact ok_hi (by om) (by unfold VM_HI;om) (by om))
  (by rw [row8];exact ok_hi (by om) (by unfold VM_HI;om) (by om))
  (by rw [r9_3,s120,Ne,ofNat_inj (by om) (by unfold S54_SP_F KG_SP69;om)];unfold S54_SP_F KG_SP69;om)
  (by rw [row8,s120,Ne,ofNat_inj (by om) (by unfold S54_SP_F KG_SP69;om)];unfold S54_SP_F KG_SP69;om)
  (by rw [r9_3,r8_3,mm3,mm3];exact ebT E.tab nd)
  ((g3 _ (by dc)).trans e25)
  ⟨by rw [ma],by rw [mb],e8,by unfold S54_ENT_HI at ehi;om,by om,by unfold S54_ENT_HI at ehi;om,
   by om,by om,by unfold S54_ENT_HI at ehi;omega⟩
 have pc4:v4.pc=ad MB 47:=by
  rw [p4,x1m];unfold ad;rw [BitVec.add_assoc];rfl
 have mm:∀ a,v3.getMem a=u.getMem a:=mm3
 have N3:EntsAt v3 ((s54T nds).eb i) es:=fun y hy => by
  have:=N.ents y hy
  unfold EntAt Val Sr.lw at this ⊢
  simpa only [mm] using this
 have k4:∀ r ∉ twCl,v4.getReg r=u.getReg r:=fun r hr => by
  have s1:∀ r ∈ leafClob,r ∈ twCl:=by dc
  have s2:∀ r ∈ [Reg.x1,.x5,.x25,.x9,.x27],r ∈ twCl:=by dc
  rw [g4 r (fun h => hr (s1 r h)),k3 r (fun h => hr (s2 r h))]
 have oo:∀ a,a < 2 ^ 64 -> ¬ TwS a -> (a < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a) -> gw v4 a=gw u a :=
  fun a ha h1 h2 => by
   refine (o4 _ ?_).trans (mm _)
   rw [s120,tnat (by unfold S54_SP_F KG_SP69;om),tnat ha]
   simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,ma,mb]
   unfold TwS at h1
   unfold S54_SP_F KG_SP69 at h1 ⊢
   om
 have nd':(∃ j < es.length,Dup (keyAt v3 ((s54T nds).eb i)) es.length j) <-> ¬ (es.map PEnt.v).Nodup:=by
  rw [Top.nodup_iff];push Not
  exact ⟨fun ⟨j,hj,d⟩ => ⟨j,hj,(Top.dup_iff N3 hj).1 d⟩,fun ⟨j,hj,d⟩ => ⟨j,hj,(Top.dup_iff N3 hj).2 d⟩⟩
 have cost:=clog_le (m:=es.length) (by om)
 obtain ⟨v5,H5,m5⟩:=twBr v4 pc4
 have G5:RegsPreserved twCl u v5:=fun r hr => (H5.regs r (by simp)).trans (k4 r hr)
 have E5:∀ {A:Nat -> Prop},Fr A u v5 -> (∀ a,A a -> ¬ EnvZ a) -> SEnv nds v5:=fun fr hA =>
  E.fr (fun r hr => G5 r (by revert r;dc)) fr hA
 by_cases d:∃ j < es.length,Dup (keyAt v3 ((s54T nds).eb i)) es.length j
 ·
  rw [if_pos d] at x17
  rw [x17,if_neg (by dc)] at H5
  have fr:Fr TwD u v5:=fun a ha hn => by
   rw [show gw v5 a=gw v4 a from m5 _]
   exact oo a ha (fun h => hn (.inl h)) (by unfold TwD at hn;om)
  have keepE:∀ a,a % 8=0 -> 0x190000 ≤ a -> a < S54_ENT_HI -> (a < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a) ->
      gw v5 a=gw u a:=fun a h8 h1 h2 h3 => by
   rw [show gw v5 a=gw v4 a from m5 _]
   exact oo a (by unfold S54_ENT_HI at h2;om) (by unfold TwS S54_SP_F KG_SP69;unfold S54_ENT_HI at h2;om) h3
  have keepT:∀ a,S54_TAB_LO ≤ a -> a < S54_TAB_HI -> gw v5 a=gw u a:=fun a h1 h2 =>
   fr a (by unfold S54_TAB_HI at h2;om) (by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI;unfold S54_TAB_LO S54_TAB_HI at *;om)
  have LA:S54LazyAt (s54T nds) v5 (.join β n tl tr) 1 0 st:=S54LazyAt.mark le_rfl (fun r h => by cases h) la fun j es' hj => by
   obtain ⟨j1,j2,-⟩:=S54AtE.nd f la hj
   change j < 2*412 at j2
   refine ⟨fun z hz => fr _ (by unfold Tab.sa;om) (by unfold TwD TwS Tab.sa S54_SP_F KG_SP69 S54_ENT_HI;om),fun hj2 => ?_⟩
   have ndj:(s54T nds).Nd j:=⟨hj2,j2⟩
   obtain ⟨rd',N'⟩:=S54LazyAt.node le_rfl la hj hj2
   have rj:=N'.room
   obtain ⟨-,b8,b0,b1⟩:=s54_eb_ok nds ndj
   obtain ⟨-,l8,l0,l1⟩:=s54_lb_ok nds ndj
   obtain ⟨-,mo,-⟩:=s54_mod_ok nds ndj
   have hbt:(s54T nds).bt j=s54Mod j:=rfl
   have lbS:∀ y < (s54T nds).bt j,gw v5 ((s54T nds).lb j+8*y)=gw u ((s54T nds).lb j+8*y) :=
    fun y hy => keepT _ (by om) (by om)
   by_cases ji:j=i
   · subst ji
     have le:es'.length=es.length:=by
      have q:=congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
      rwa [tnat (by om),tnat (by om)] at q
     have N3':EntsAt v3 ((s54T nds).eb j) es':=fun y hy => by
      have:=N'.ents y hy
      unfold EntAt Val Sr.lw at this ⊢
      simpa only [mm] using this
     refine ⟨fun y hy => ?_,lbS⟩
     obtain ⟨t0,t1,t2⟩:=ents y (by om)
     refine ⟨(m5 _).trans (t0.trans (mm _)),(m5 _).trans (t1.trans (mm _)),?_⟩
     rw [show v5.getMem _=v4.getMem _ from m5 _]
     by_cases dy:Dup (keyAt v3 ((s54T nds).eb j)) es.length y
     · rw [if_pos dy,mm] at t2
       exact .inr ⟨t2,(Top.dup_iff N3' hy).1 (by rwa [le])⟩
     · rw [if_neg dy,mm] at t2
       exact .inl t2
   · have own:∀ a,(s54T nds).eb j ≤ a -> a < (s54T nds).eb j+24*(s54T nds).room j ->
         a < (s54T nds).eb i \/ (s54T nds).eb i+24*es.length ≤ a:=fun a h1 h2 => by
      by_contra hh
      exact ji (s54T_sep nds j i a (by om) (by om) (by om) (by om) (.inr ⟨ndj,.inl ⟨h1,h2⟩⟩)
       (.inr ⟨nd,.inl ⟨by om,by omega⟩⟩))
     refine ⟨fun y hy => ⟨keepE _ (by om) (by om) (by om) (own _ (by om) (by om)),
      keepE _ (by om) (by om) (by om) (own _ (by om) (by om)),
      .inl (keepE _ (by om) (by om) (by om) (own _ (by om) (by om)))⟩,lbS⟩
  refine ⟨v5,n1+3+1+n4+1,_,by om,(((H1.run.trans H2.run).trans R3).trans R4).trans H5.run,G5,
   E5 fr fun a h => by unfold TwD TwS EnvZ S54_SP_F KG_SP69 S54_ENT_HI at *;om,.inr ⟨H5.pc,LA,fr,es,he,nd'.1 d⟩⟩
 · rw [if_neg d] at x17
   rw [x17,if_pos rfl] at H5
   obtain ⟨v6,H6,e8',m6⟩:=twE v5 H5.pc
   have G6:RegsPreserved twCl u v6:=fun r hr => (H6.regs r (fun h => hr (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl <;> dc))).trans (G5 r hr)
   have fr:Fr TwS u v6:=fun a ha hn => by
    rw [show gw v6 a=gw v4 a from (m6 _).trans (m5 _)]
    by_cases hin:(s54T nds).eb i ≤ a /\ a < (s54T nds).eb i+24*es.length
    · have a8:a % 8=0:=by unfold TwS S54_SP_F KG_SP69 S54_ENT_HI at hn;unfold S54_ENT_HI at ehi;om
      obtain ⟨y,z,hz,rfl⟩:∃ y z,(z=0 \/ z=8 \/ z=16) /\ a=(s54T nds).eb i+24*y+z :=
       ⟨(a - (s54T nds).eb i) / 24,(a - (s54T nds).eb i) % 24,by om,by omega⟩
      have hy:y < es.length:=by om
      obtain ⟨t0,t1,t2⟩:=ents y hy
      rw [if_neg (fun h => d ⟨y,hy,h⟩)] at t2
      rcases hz with rfl | rfl | rfl
      · exact t0.trans (mm _)
      · exact t1.trans (mm _)
      · exact t2.trans (mm _)
    · exact oo a ha hn (by om)
   have r8_5:v5.getReg .x8=W64 i:=(H5.regs .x8 (by simp)).trans ((g4 .x8 (by dc)).trans r8_3)
   have r20:v5.getReg .x20=412#64:=(G5 _ (by dc)).trans E.s4
   refine ⟨v6,n1+3+1+n4+1+3,_,by om,((((H1.run.trans H2.run).trans R3).trans R4).trans H5.run).trans H6.run,G6,
    E.fr (fun r hr => G6 r (by revert r;dc)) fr (fun a h => by unfold TwS EnvZ S54_SP_F KG_SP69 S54_ENT_HI at *;om),
    .inl ⟨?_,by rw [e8',r8_5,show (1#64:Word)=W64 1 from rfl,add_nat],⟨k,k1,?_,?_,hk1,hk2⟩,fr,
     fun es' he' => ?_⟩⟩
   · rw [H6.pc];congr 1
     have:(v5.getReg .x8+1#64).toNat < (v5.getReg .x20 <<< 1).toNat <-> i+1 < 824:=by
      rw [r8_5,r20,show (1#64:Word)=W64 1 from rfl,add_nat,tnat (by om)];rfl
     by_cases h:i+1 < 824
     · rw [if_pos (this.2 h),if_pos h]
     · rw [if_neg (fun h' => h (this.1 h')),if_neg h]
   · rw [H6.keep .x27,H5.regs .x27 (by simp),g4 .x27 (by dc),g3 .x27 (by dc),H2.regs .x27 (by dc),h27]
   · rw [H6.keep .x9,H5.regs .x9 (by simp),g4 .x9 (by dc),g3 .x9 (by dc),H2.regs .x9 (by dc),h9']
   · obtain ⟨rd',N'⟩:=S54LazyAt.node le_rfl la he' i2
     have le:es'.length=es.length:=by
      have rn':=N'.room
      have q:=congrArg BitVec.toNat (N'.cnt.symm.trans N.cnt)
      rwa [tnat (by om),tnat (by om)] at q
     have N3':EntsAt v3 ((s54T nds).eb i) es':=fun y hy => by
      have:=N'.ents y hy
      unfold EntAt Val Sr.lw at this ⊢
      simpa only [mm] using this
     rw [Top.nodup_iff]
     intro y hy ty
     exact d ⟨y,by om,by have:=(Top.dup_iff N3' hy).2 ty;rwa [le] at this⟩
def twB:Nat -> Nat -> Nat
 | 0,_ => 0
 | N+1,i => 276*Top.cc (s54T []) i+400+twB N (i+1)
set_option maxRecDepth 100000 in
theorem twB_le:twB 822 2 ≤ 17000000:=by decide +kernel
theorem fr_refl {A:Nat -> Prop} {s:MachineState}:Fr A s s:=fun _ _ _ => rfl
theorem tw_loop {nds:List (List Node)} {c:Ctx} {β n k0:Nat} {tl tr:Tr} {st:PSt}
    (f:Fits (s54T nds) c (.join β n tl tr) 1 k0 0)
    (sm:∀ j es,S54AtE st 1 j es -> 2 ≤ j -> es.length ≤ Top.cc (s54T nds) j) :
    ∀ (N i:Nat) (u:MachineState),i+N=824 -> 2 ≤ i -> SEnv nds u -> S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 st ->
     u.pc=ad MB (if i < 824 then 40 else 51) -> u.getReg .x8=W64 i -> LvP u i ->
     ∃ v ns cs,ns ≤ twB N i /\ SafeSteps s54KgImage u ns cs v /\ RegsPreserved twCl u v /\ SEnv nds v /\
      ((v.pc=ad MB 51 /\ Fr TwS u v /\ ∀ j,i ≤ j -> j < 824 -> ∀ es,S54AtE st 1 j es -> (es.map PEnt.v).Nodup) \/
       (v.pc=ad MB 79 /\ S54LazyAt (s54T nds) v (.join β n tl tr) 1 0 st /\ Fr TwD u v /\
        ∃ j es,2 ≤ j /\ S54AtE st 1 j es /\ ¬ (es.map PEnt.v).Nodup))
 | 0,i,u,h,_,E,la,hpc,_,_ => ⟨u,0,0,le_rfl,SafeSteps.refl _,fun _ _ => rfl,E,
     .inl ⟨by rw [hpc,if_neg (by om)],fr_refl,fun j j1 j2 => by omega⟩⟩
 | N+1,i,u,h,i2,E,la,hpc,r8,L => by
  rw [if_pos (by om)] at hpc
  obtain ⟨v,ns,cs,hn,R,G,E',res⟩:=tw_row f sm E la i2 (by om) hpc r8 L
  have cc_eq:Top.cc (s54T nds) i=Top.cc (s54T []) i:=rfl
  rcases res with ⟨pv,r8',L',fr,nd⟩ | ⟨pv,la',fr,es,he,nd⟩
  · have la':=lazy_fr fr (fun a h1 h2 => by unfold TwS OwnZ S54_SP_F KG_SP69 S54_ENT_HI S54_TAB_LO S54_TAB_HI at *;om)
     f le_rfl (fun r h => by cases h) la
    obtain ⟨w,ns',cs',hn',R',G',E'',res'⟩:=tw_loop f sm N (i+1) v (by om) (by om) E' la' pv r8' L'
    refine ⟨w,ns+ns',cs+cs',by unfold twB;rw [← cc_eq];om,R.trans R',G.trans G' (by simp) (by simp),E'',?_⟩
    rcases res' with ⟨pw,fw,nd'⟩ | ⟨pw,lw,fw,x⟩
    · refine .inl ⟨pw,fr.trans fw (fun _ h => h) (fun _ h => h),fun j j1 j2 => ?_⟩
      rcases Nat.eq_or_lt_of_le j1 with rfl | l
      · exact nd
      · exact nd' j l j2
    · exact .inr ⟨pw,lw,fr.trans fw (fun _ h => .inl h) (fun _ h => h),x⟩
  · exact ⟨v,ns,cs,by unfold twB;rw [← cc_eq];om,R,G,E',.inr ⟨pv,la',fr,i,es,i2,he,nd⟩⟩
shrincs_block kEN:=rawRun {} (mS 0 11) 0x1000#64 11
theorem enS (s:MachineState) (hpc:s.pc=ad MB 0) (h0:OK (s.getReg .x2)) (h1:OK (s.getReg .x2+8#64)) :
    ∃ t,Sp 11 11 17 [.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24] s t /\
     t.getReg .x2=s.getReg .x2+0xffffffffffffff70#64 /\ t.getReg .x9=s.getReg .x2 /\
     t.getReg .x18=24#64 /\ t.getReg .x19=0x50000#64 /\ t.getReg .x20=s.getMem (s.getReg .x2) /\
     t.getReg .x21=s.getMem (s.getReg .x2+8#64) /\ t.getReg .x23=s.getMem (s.getReg .x2) >>> 1 /\
     t.getReg .x22=0x110000#64 /\ t.getReg .x8=1#64 /\ t.getReg .x24=0x110020#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kEN rfl (msub 0 11) s hpc (by
     simp only [Result.obligsSafe,kEN.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
     exact ⟨h1,h0⟩),?_,SymState.regsPreserved rfl s _⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [kEN.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 all_goals simp only [SGR,kEN.res,RegFile.get,E.eval,BinOp.eval,BVZ,memEval,Addr.eval,shN 1]
shrincs_block kG1:=rawRun {} (mS 79 3) 0x1000#64 9
shrincs_block kG2:=rawRun {} (mS 82 3) 0x1000#64 9
shrincs_block kU1:=rawRun {} (mS 249 3) 0x1000#64 9
shrincs_block kU2:=rawRun {} (mS 252 5) 0x1000#64 9
theorem gS1 (s:MachineState) (hpc:s.pc=ad MB 79) :
    ∃ t,Sp 3 3 (if ¬ (1#64:Word).toNat < (s.getReg .x20).toNat then 85 else 82) [.x8,.x9] s t /\ t.getReg .x8=1#64 /\
     t.getReg .x9=s.getReg .x2+144#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kG1 rfl (msub 79 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kG1.res,E.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem gS2 (s:MachineState) (hpc:s.pc=ad MB 82) :
    ∃ t,Sp 3 3 81 [.x8,.x9] s t /\ t.getReg .x8=s.getReg .x8 <<< 1 /\
     t.getReg .x9=s.getReg .x9+64#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kG2 rfl (msub 82 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),(rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kG2.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem uS1 (s:MachineState) (hpc:s.pc=ad MB 249) :
    ∃ t,Sp 3 3 (if s.getReg .x8 &&& 1#64=0#64 then 81 else 252) [.x5,.x8] s t /\ t.getReg .x8=s.getReg .x8+1#64 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kU1 rfl (msub 249 3) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kU1.res,E.eval,CmpOp.eval,BinOp.eval];exact pcT (cE _ _) rfl rfl
theorem uS2 (s:MachineState) (hpc:s.pc=ad MB 252) :
    ∃ t,Sp 5 5 (if (s.getReg .x8+18446744073709551615#64) >>> 1=1#64 then 257 else 100) [.x5,.x8,.x9] s t /\
     t.getReg .x8=(s.getReg .x8+18446744073709551615#64) >>> 1 /\ t.getReg .x9=s.getReg .x9+18446744073709551552#64 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kU2 rfl (msub 252 5) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  ?_,?_,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [kU2.res,E.eval,CmpOp.eval,BinOp.eval]
   exact pcF (by rw [shN 1];exact cN _ _) rfl rfl
 all_goals simp only [SGR,kU2.res,RegFile.get,E.eval,BinOp.eval,BVZ,shN 1]
shrincs_block kR1:=rawRun {} (mS 257 1) 0x1000#64 1
shrincs_block kR2:=rawRun {} (mS 259 1) 0x1000#64 1
shrincs_block kR3:=rawRun {} (mS 260 1) 0x1000#64 9
shrincs_block kR4:=rawRun {} (mS 261 1) 0x1000#64 1
shrincs_block kR5:=rawRun {} (mS 263 6) 0x1000#64 6
shrincs_block kR6:=rawRun { noAlias:=true } (mS 270 8) 0x1000#64 9
theorem wu_lo {a b:Nat} (ha:a < 2 ^ 32) (hb:b < 2 ^ 32) :
    (UnOp.ld LoadKind.wu 0).eval (W64 (a+2 ^ 32*b))=W64 a:=by
 show (extractWord32 _ (0 / 4)).zeroExtend 64=_
 rw [Nat.mul_comm];exact extractWord32_0_ofNat ha hb
theorem hu_fld (w:Word):((UnOp.ld LoadKind.hu 6).eval w).toNat=w.toNat / 2 ^ 48 % 2 ^ 16:=by
 show ((extractHalfword w (6 / 2)).zeroExtend 64).toNat=_
 rw [extractHalfword_zeroExtend_toNat]
theorem rS1 (s:MachineState) (hpc:s.pc=ad MB 257) :
    ∃ t,Sp 1 1 258 [.x28] s t /\ t.getReg .x28=2#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR1 rfl (msub 257 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kR1.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem rS2 (s:MachineState) (hpc:s.pc=ad MB 259) (h0:(s.getReg .x5).toNat % 8=0)
    (h1:ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x5) 4=true) :
    ∃ t,Sp 1 1 260 [.x27] s t /\ t.getReg .x27=(UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)) /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR2 rfl (msub 259 1) s hpc (by
     simp only [Result.obligsSafe,kR2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
     exact ⟨h0,h1⟩),?_,SymState.regsPreserved rfl s _⟩,?_,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [kR2.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,kR2.res,RegFile.get,E.eval,BinOp.eval,BVZ,memEval,Addr.eval]
theorem rS3 (s:MachineState) (hpc:s.pc=ad MB 260) :
    ∃ t,Sp 1 1 (if s.getReg .x27=0#64 then 279 else 261) [] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR3 rfl (msub 260 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kR3.res,E.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem rS4 (s:MachineState) (hpc:s.pc=ad MB 261) :
    ∃ t,Sp 1 1 262 [.x10] s t /\ t.getReg .x10=s.getReg .x27+18446744073709551615#64 /\ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR4 rfl (msub 261 1) s hpc (by trivial),?_,SymState.regsPreserved rfl s _⟩,
  (rfl),SymState.memEq_of_nil rfl s _⟩
 rw [SPC];dsimp only [kR4.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
theorem rS5 (s:MachineState) (hpc:s.pc=ad MB 263) (h0:OK (s.getReg .x10)) (h1:OK (s.getReg .x9+88#64)) :
    ∃ t,Sp 6 6 269 [.x28,.x30,.x31] s t /\ t.getReg .x28=3#64 /\
     t.getReg .x30=(s.getMem (s.getReg .x10) &&& (s.getMem (s.getReg .x9+88#64)+18446744073709551615#64)) <<< 3 /\
     ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR5 rfl (msub 263 6) s hpc (by
     simp only [Result.obligsSafe,kR5.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
     first | exact ⟨h1,h0⟩ | exact ⟨h0,h1⟩),?_,SymState.regsPreserved rfl s _⟩,(rfl),?_,SymState.memEq_of_nil rfl s _⟩
 · rw [SPC];dsimp only [kR5.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 · simp only [SGR,kR5.res,RegFile.get,E.eval,BinOp.eval,BVZ,memEval,Addr.eval,shN 3]
theorem rS6 (s:MachineState) (hpc:s.pc=ad MB 270)
    (h0:s.getReg .x10+16#64 ≠ s.getReg .x19+120#64) (h1:s.getReg .x10+16#64 ≠ s.getReg .x19+88#64)
    (h2:(s.getReg .x10).toNat % 8=0)
    (h3:ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x10+22#64) 2=true)
    (h4:OK (s.getReg .x19+88#64)) (h5:OK (s.getReg .x19+120#64))
    (h6:(s.getReg .x5+s.getReg .x30).toNat % 8=0)
    (h7:ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe.safeAccessValid (s.getReg .x5+s.getReg .x30) 4=true) :
    ∃ t,Sp 8 8 (if (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5+s.getReg .x30))=0#64 then 260 else 278)
        [.x5,.x6,.x11,.x27] s t /\
     t.getReg .x27=(UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x10+16#64)) /\
     ∀ a,t.getMem a=if a=s.getReg .x19+88#64 then s.getReg .x27+18446744073709551615#64
      else if a=s.getReg .x19+120#64 then
       (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5+s.getReg .x30))+18446744073709551615#64
      else s.getMem a:=by
 refine ⟨_,⟨symRun_safe_reloc kR6 rfl (msub 270 8) s hpc (by
     simp only [Result.obligsSafe,kR6.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
     exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩),?_,SymState.regsPreserved rfl s _⟩,?_,fun a => ?_⟩
 · rw [SPC];dsimp only [kR6.res,E.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
 · simp only [SGR,kR6.res,RegFile.get,E.eval,BinOp.eval,BVZ,memEval,Addr.eval]
 · simp only [SGM,kR6.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ];rfl
theorem callHead {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21}
    (hw:mS k 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=S54_PC_ms_ub_head) (s:MachineState) (hpc:s.pc=ad MB k)
    (h0:OK (s.getReg .x9+104#64)) (h1:OK (s.getReg .x9+120#64)) :
    ∃ t,SafeSteps s54KgImage s 6 6 t /\ t.pc=ad MB (k+1) /\
     t.getReg .x5=s.getReg .x28 <<< ((s.getMem (s.getReg .x9+104#64)).toNat % 64)+s.getMem (s.getReg .x9+120#64) /\
     RegsPreserved [.x1,.x5,.x6,.x7] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 obtain ⟨u,h1',p1,_,r1,g1,m1⟩:=s54_call_safe (hw ▸ msub k 1 (by om)) hd ht s hpc
 obtain ⟨v,h2,p2,e2,g2,m2⟩:=s54_ms_ub_head_safe u p1 (by rw [g1 _ (by dc)];exact h0)
  (by rw [g1 _ (by dc)];exact h1)
 refine ⟨v,h1'.trans h2,by rw [p2,r1];unfold ad;rw [BitVec.add_assoc,ad8,Nat.mul_succ],?_,?_,fun a => (m2 a).trans (m1 a)⟩
 · rw [e2,g1 _ (by dc),g1 _ (by dc),m1,m1]
 · exact g1.trans g2 (by simp) (by simp)
theorem callKids (s:MachineState) (hpc:s.pc=ad MB 262) (h18:s.getReg .x18=24#64)
    (h0:OK (s.getReg .x9+64#64)) (h1:OK (s.getReg .x9+72#64)) :
    ∃ t,SafeSteps s54KgImage s 12 21 t /\ t.pc=ad MB 263 /\
     t.getReg .x10=s.getReg .x8 <<< 1*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64) +
      s.getReg .x10*24#64 /\
     RegsPreserved [.x1,.x6,.x10,.x11,.x28,.x29] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 obtain ⟨u,h1',p1,_,r1,g1,m1⟩:=s54_call_safe (p:=ad MB 262) (tgt:=S54_PC_ms_kids) (w:=0x1f0000ef#32)
  (off:=0x1f0#21) ((show mS 262 1=[0x1f0000ef#32] by dc) ▸ msub 262 1) rfl (by dc) s hpc
 obtain ⟨v,h2,p2,e2,-,g2,m2⟩:=s54_ms_kids_safe u p1 ((g1 _ (by dc)).trans h18)
  (by rw [g1 _ (by dc)];exact h0) (by rw [g1 _ (by dc)];exact h1)
 refine ⟨v,h1'.trans h2,by rw [p2,r1];unfold ad;rw [BitVec.add_assoc];rfl,?_,?_,fun a => (m2 a).trans (m1 a)⟩
 · rw [e2,g1 _ (by dc),g1 _ (by dc),g1 _ (by dc),m1,m1]
 · exact g1.trans g2 (by simp) (by simp)
theorem w13:s54W 1 3=524288#64:=by dc
theorem mod2:s54Mod 2=524288:=by dc
theorem mod3:s54Mod 3=524288:=by dc
abbrev rtCl:List Reg:=[.x1,.x5,.x6,.x7,.x10,.x11,.x27,.x28,.x29,.x30,.x31]
def RtW (a:Nat):Prop:=a=0x50058 \/ a=0x50078
structure RootIn (nds:List (List Node)) (l r:PSt) (ul ur:List Nat) (s:MachineState):Prop where
 env:SEnv nds s
 r8:s.getReg .x8=1#64
 r9:s.getReg .x9=W64 KG_SP69
 e2:EntsAt s ((s54T nds).eb 2) l.es
 e3:EntsAt s ((s54T nds).eb 3) r.es
 l2:l.es.length ≤ (s54T nds).room 2
 l3:r.es.length ≤ (s54T nds).room 3
 u2:Bkt 48 s ((s54T nds).ub 2) ((s54T nds).eb 2) ul
 u3:S54Bkts 48 s ((s54T nds).ub 3) ((s54T nds).eb 3) ((s54T nds).bt 3) r.es ur
 ul:∀ j ∈ ul,j < l.es.length
 ur:∀ j ∈ ur,j < r.es.length
theorem lo_mod (v:Node):(nodeLo0 v &&& (524288#64+18446744073709551615#64)).toNat=v.toNat % 524288:=by
 rw [BitVec.toNat_and,show (524288#64+18446744073709551615#64:Word)=W64 (2 ^ 19 - 1) by dc,
  tnat (by dc),Nat.and_two_pow_sub_one_eq_mod]
 unfold nodeLo0
 simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
 rw [Nat.mod_mod_of_dvd _ (by decide:2 ^ 19 ∣ 2 ^ 64)];rfl
theorem hd1_lt {L:List Nat} {n:Nat} (h:∀ x ∈ L,x < n):hd1 L ≤ n:=by
 cases L with
 | nil => simp [hd1]
 | cons x L => simp only [hd1];exact h x (List.mem_cons_self ..)
theorem hd1_rev_lt {L:List Nat} {n:Nat} (h:∀ x ∈ L,x < n):hd1 L.reverse ≤ n :=
 hd1_lt fun x hx => h x (List.mem_reverse.1 hx)
theorem pairs_cons (b:Nat) (l r:PSt) (x:Nat) (L R:List Nat) :
    pairsP b l r (x :: L) R=(R.filter fun y => agree b (l.at' x) (r.at' y)).map (fun y => (x,y)) ++ pairsP b l r L R:=by
 simp [pairsP,List.flatMap_cons]
theorem filt_res (b:Nat) (l r:PSt) (x:Nat) (R:List Nat) :
    (R.filter fun y => agree b (l.at' x) (r.at' y))=inResidue b r.es R ((l.at' x).toNat % b):=by
 unfold inResidue agree PSt.at'
 congr 1;funext y
 exact Bool.beq_comm
theorem sub1 (x:Nat) (h:x+1 < 2 ^ 64):W64 (x+1)+18446744073709551615#64=W64 x:=by
 apply BVE
 rw [BVA,tnat h,tnat (show x < 2 ^ 64 by om)]
 show (x+1+18446744073709551615) % 2 ^ 64=x
 om
theorem rootL {nds:List (List Node)} {l r:PSt} {ul ur:List Nat} {s:MachineState} (I:RootIn nds l r ul ur s) :
    ∀ (L:List Nat) (v:MachineState),v.pc=ad MB 260 -> v.getReg .x27=W64 (hd1 L) ->
     Chain 48 s ((s54T nds).eb 2) L -> (∀ j ∈ L,j < l.es.length) -> (∀ q ∉ rtCl,v.getReg q=s.getReg q) -> Fr RtW s v ->
     ∃ w ns cs,ns ≤ 34*L.length+2 /\ SafeSteps s54KgImage v ns cs w /\ RegsPreserved rtCl v w /\ Fr RtW s w /\
      ((pairsP 524288 l r L ur=[] /\ w.pc=S54_PC_kg_finish) \/
       (∃ x y P,pairsP 524288 l r L ur=(x,y) :: P /\ w.pc=ad MB 51 /\
          gw w 0x50058=W64 x /\ gw w 0x50078=W64 y))
 | [],v,hpc,h27,_,_,_,fr => by
  obtain ⟨w,H,m⟩:=rS3 v hpc
  rw [if_pos (by rw [h27];rfl)] at H
  exact ⟨w,1,1,by simp,H.run,fun q _ => H.regs q (by simp),fun a ha hn => (m _).trans (fr a ha hn),
   .inl ⟨by simp [pairsP],H.pc⟩⟩
 | x :: L,v,hpc,h27,ch,hL,kr,fr => by
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  have E:=I.env
  have nd2:(s54T nds).Nd 2:=⟨le_rfl,by change 2 < 2*412;decide⟩
  have nd3:(s54T nds).Nd 3:=⟨by dc,by change 3 < 2*412;decide⟩
  have rm2:=(s54_room_le nds nd2).1
  have rm3:=(s54_room_le nds nd3).1
  obtain ⟨-,e28,e2lo,e2hi⟩:=s54_eb_ok nds nd2
  obtain ⟨u3eq,u38,u3lo,u3hi⟩:=s54_ub_ok nds nd3
  obtain ⟨-,md3,-⟩:=s54_mod_ok nds nd3
  have hx:x < l.es.length:=hL x (List.mem_cons_self ..)
  have l2:=I.l2
  have r3:=I.l3
  have mv:∀ a,a < 2 ^ 64 -> ¬ RtW a -> gw v a=gw s a:=fr
  have rw0:∀ k,k < 8 -> v.getMem (W64 (KG_SP69+64+8*k))=s54W 1 k:=fun k hk => by
   refine (mv _ (by unfold KG_SP69;om) (by unfold RtW KG_SP69;om)).trans ?_
   exact rowW54 E (i:=2) (by dc) (by dc) hk
  have k8:v.getReg .x8=1#64:=(kr _ (by dc)).trans I.r8
  have k9:v.getReg .x9=W64 KG_SP69:=(kr _ (by dc)).trans I.r9
  have k18:v.getReg .x18=24#64:=(kr _ (by dc)).trans E.s2
  have k19:v.getReg .x19=0x50000#64:=(kr _ (by dc)).trans E.s3
  have a9:∀ k,v.getReg .x9+W64 (64+8*k)=W64 (KG_SP69+64+8*k):=fun k => by
   rw [k9,add_nat];congr 1;om
  obtain ⟨v1,H1,m1⟩:=rS3 v hpc
  rw [if_neg (by
   rw [h27,show hd1 (x :: L)=x+1 from rfl];intro h
   have:=congrArg BitVec.toNat h;rw [tnat (by om)] at this;simp at this)] at H1
  obtain ⟨v2,H2,e10,m2⟩:=rS4 v1 H1.pc
  rw [H1.regs .x27 (by simp),h27,show hd1 (x :: L)=x+1 from rfl,sub1 x (by om)] at e10
  have g2:∀ q ∉ [Reg.x10],v2.getReg q=v.getReg q:=fun q hq => (H2.regs q hq).trans (H1.regs q (by simp))
  obtain ⟨v3,R3,p3,e10',g3,m3⟩:=callKids v2 H2.pc ((g2 _ (by dc)).trans k18)
   (by rw [g2 _ (by dc),show (64#64:Word)=W64 (64+8*0) from rfl,a9]
       exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
   (by rw [g2 _ (by dc),show (72#64:Word)=W64 (64+8*1) from rfl,a9]
       exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
  have mm2:∀ a,v2.getMem a=v.getMem a:=fun a => (m2 a).trans (m1 a)
  have eb2:v3.getReg .x10=W64 ((s54T nds).eb 2+24*x):=by
   rw [e10',g2 _ (by dc),g2 _ (by dc),k8,e10,mm2,mm2,
    show (72#64:Word)=W64 (64+8*1) from rfl,show (64#64:Word)=W64 (64+8*0) from rfl,
    a9,a9]
   have e:=ebT (nds:=nds) E.tab nd2
   rw [show (s54T nds).row 2=KG_SP69+64+8*0 from rfl,show (8#64:Word)=W64 8 from rfl,add_nat,
    show KG_SP69+64+8*0+8=KG_SP69+64+8*1 from rfl] at e
   have q1:v.getMem (W64 (KG_SP69+64+8*1))=s.getMem (W64 (KG_SP69+64+8*1)) :=
    mv _ (by unfold KG_SP69;om) (by unfold RtW KG_SP69;om)
   have q0:v.getMem (W64 (KG_SP69+64+8*0))=s.getMem (W64 (KG_SP69+64+8*0)) :=
    mv _ (by unfold KG_SP69;om) (by unfold RtW KG_SP69;om)
   rw [← q1,← q0] at e
   rw [show (1#64:Word) <<< 1=W64 2 by dc,BitVec.mul_comm,e,mul24]
  have g3':∀ q ∉ rtCl,v3.getReg q=v.getReg q:=fun q hq => by
   have sK:∀ q ∈ [Reg.x1,.x6,.x10,.x11,.x28,.x29],q ∈ rtCl:=by dc
   have sA:∀ q ∈ [Reg.x10],q ∈ rtCl:=by dc
   rw [g3 q (fun h => hq (sK q h)),g2 q (fun h => hq (sA q h))]
  have mm3:∀ a,v3.getMem a=v.getMem a:=fun a => (m3 a).trans (mm2 a)
  have ex:=I.e2 x hx
  obtain ⟨⟨ev0,ev1,evh⟩,-,-,-⟩:=ex
  obtain ⟨v4,H4,h28,e30,m4⟩:=rS5 v3 p3
   (by rw [eb2];exact okW (by om) (by unfold VM_LO;unfold S54_ENT_HI at e2hi;om))
   (by rw [g3' _ (by dc),show (88#64:Word)=W64 (64+8*3) from rfl,a9]
       exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
  set res:=(l.at' x).toNat % 524288 with hres
  have e30':v4.getReg .x30=W64 (8*res):=by
   rw [e30,eb2,g3' _ (by dc),show (88#64:Word)=W64 (64+8*3) from rfl,a9,mm3,mm3]
   rw [show v.getMem (W64 (KG_SP69+64+8*3))=s54W 1 3 from rw0 3 (by dc),w13]
   rw [show v.getMem (W64 ((s54T nds).eb 2+24*x))=s.getMem (W64 ((s54T nds).eb 2+24*x)) from
    mv _ (by unfold S54_ENT_HI at e2hi;om) (by unfold RtW;om),ev0]
   apply BVE
   rw [BitVec.toNat_shiftLeft,lo_mod,tnat (by om),Nat.shiftLeft_eq]
   have:res < 524288:=Nat.mod_lt _ (by dc)
   rw [hres];unfold PSt.at';om
  have rl:res < 524288:=Nat.mod_lt _ (by dc)
  have sB:∀ q ∈ [Reg.x28,.x30,.x31],q ∈ rtCl:=by dc
  have g4:∀ q ∉ rtCl,v4.getReg q=v.getReg q:=fun q hq => (H4.regs q (fun h => hq (sB q h))).trans (g3' q hq)
  obtain ⟨v5,R5,p5,e5,g5,m5⟩:=callHead (k:=269) (w:=0x1ac000ef#32) (off:=0x1ac#21) (by dc) (by dc) rfl
   (by dc) v4 H4.pc
   (by rw [g4 _ (by dc),show (104#64:Word)=W64 (64+8*5) from rfl,a9]
       exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
   (by rw [g4 _ (by dc),show (120#64:Word)=W64 (64+8*7) from rfl,a9]
       exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
  have mm4:∀ a,v4.getMem a=v.getMem a:=fun a => (m4 a).trans (mm3 a)
  have ub3:v5.getReg .x5=W64 ((s54T nds).ub 3):=by
   rw [e5,h28,g4 _ (by dc),show (104#64:Word)=W64 (64+8*5) from rfl,
    show (120#64:Word)=W64 (64+8*7) from rfl,a9,a9,mm4,mm4,rw0 5 (by dc),rw0 7 (by dc)]
   rw [← u3eq,← s54T_w01 nds 1 7 (by dc)]
   congr 1
  have sH:∀ q ∈ [Reg.x1,.x5,.x6,.x7],q ∈ rtCl:=by dc
  have x30:v5.getReg .x30=W64 (8*res):=(g5 .x30 (by dc)).trans e30'
  have x10:v5.getReg .x10=W64 ((s54T nds).eb 2+24*x) :=
   (g5 .x10 (by dc)).trans ((H4.regs .x10 (by dc)).trans eb2)
  have G5:∀ q ∉ rtCl,v5.getReg q=v.getReg q:=fun q hq => (g5 q (fun h => hq (sH q h))).trans (g4 q hq)
  have mm5:∀ a,v5.getMem a=v.getMem a:=fun a => (m5 a).trans (mm4 a)
  have x27:v5.getReg .x27=W64 (x+1):=by
   rw [g5 .x27 (by dc),H4.regs .x27 (by dc),g3 .x27 (by dc),H2.regs .x27 (by dc),
    H1.regs .x27 (by simp),h27];rfl
  have x19:v5.getReg .x19=0x50000#64:=(G5 _ (by dc)).trans k19
  have hbt:(s54T nds).bt 3=524288:=mod3
  have md3':res < s54Alloc 3:=by rw [mod3] at md3;om
  have u3hi':=u3hi
  have hres8:((s54T nds).ub 3+8*res) < S54_TAB_HI:=by om
  set R':=inResidue ((s54T nds).bt 3) r.es ur res with hR'
  have bk:=I.u3 res (by rw [hbt];exact rl)
  rw [← hR'] at bk
  have hR:∀ y ∈ R',y < r.es.length:=fun y hy => I.ur y (List.mem_of_mem_filter hy)
  have h1R:=hd1_lt hR
  have h1R':=hd1_rev_lt hR
  have a530:v5.getReg .x5+v5.getReg .x30=W64 ((s54T nds).ub 3+8*res):=by
   rw [ub3,x30,add_nat]
  have lw5:(UnOp.ld LoadKind.wu 0).eval (v5.getMem (v5.getReg .x5+v5.getReg .x30))=W64 (hd1 R'):=by
   rw [a530,mm5,show v.getMem (W64 ((s54T nds).ub 3+8*res))=s.getMem (W64 ((s54T nds).ub 3+8*res))
    from mv _ (by unfold S54_TAB_HI at hres8;om) (by unfold RtW;unfold S54_TAB_LO at u3lo;om),bk.1]
   exact wu_lo (by om) (by om)
  have lh5:(UnOp.ld LoadKind.hu 6).eval (v5.getMem (v5.getReg .x10+16#64))=W64 (hd1 L):=by
   apply BVE
   rw [hu_fld,x10,show (16#64:Word)=W64 16 from rfl,add_nat,mm5,
    show v.getMem (W64 ((s54T nds).eb 2+24*x+16))=s.getMem (W64 ((s54T nds).eb 2+24*x+16))
    from mv _ (by unfold S54_ENT_HI at e2hi;om) (by unfold RtW;om)]
   have c1:=ch.1
   unfold fld Sr.lw at c1
   rw [c1,tnat (by have:=hd1_lt (fun j hj => hL j (List.mem_cons_of_mem _ hj));om)]
  have a16:v5.getReg .x10+16#64=W64 ((s54T nds).eb 2+24*x+16):=by
   rw [x10,show (16#64:Word)=W64 16 from rfl,add_nat]
  have a88:v5.getReg .x19+88#64=W64 0x50058:=by rw [x19];rfl
  have a120:v5.getReg .x19+120#64=W64 0x50078:=by rw [x19];rfl
  obtain ⟨v6,H6,e27',m6⟩:=rS6 v5 p5
   (by rw [a16,a120,Ne,ofNat_inj (by unfold S54_ENT_HI at e2hi;om) (by dc)];om)
   (by rw [a16,a88,Ne,ofNat_inj (by unfold S54_ENT_HI at e2hi;om) (by dc)];om)
   (by rw [x10,tnat (by unfold S54_ENT_HI at e2hi;om)];om)
   (by rw [x10,show (22#64:Word)=W64 22 from rfl,add_nat]
       exact ok_sub_lo (by om) (by unfold VM_LO;unfold S54_ENT_HI at e2hi;om))
   (by rw [a88];exact okW (by dc) (by dc))
   (by rw [a120];exact okW (by dc) (by dc))
   (by rw [a530,tnat (by unfold S54_TAB_HI at hres8;om)];om)
   (by rw [a530];exact ok_sub_lo (by om) (by unfold VM_LO;unfold S54_TAB_HI at hres8 u3hi';om))
  rw [lw5,lh5,x27,a88,a120,sub1 x (by om)] at *
  have G6:∀ q ∉ rtCl,v6.getReg q=v.getReg q:=fun q hq => (H6.regs q (fun h => hq (by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl | rfl <;> dc))).trans (G5 q hq)
  have fr6:Fr RtW s v6:=fun a ha hn => by
   have hn':¬ (a=0x50058 \/ a=0x50078):=hn
   rw [show gw v6 a=v6.getMem (W64 a) from rfl,m6,if_neg (by rw [ofNat_inj ha (by dc)];om),
    if_neg (by rw [ofNat_inj ha (by dc)];om),mm5]
   exact mv a ha hn
  have pc:pairsP 524288 l r (x :: L) ur=R'.map (fun y => (x,y)) ++ pairsP 524288 l r L ur:=by
   rw [pairs_cons,filt_res,hR',hbt]
  have steps1:SafeSteps s54KgImage v _ _ v6 :=
   ((((H1.run.trans H2.run).trans R3).trans H4.run).trans R5).trans H6.run
  by_cases hz:hd1 R'=0
  · rw [if_pos (by rw [hz])] at H6
    have hR0:R'=[]:=by
     cases hh:R' with
     | nil => rfl
     | cons y ys => rw [hh] at hz;simp [hd1] at hz
    obtain ⟨w,ns,cs,hn,R,G,frw,res'⟩:=rootL I L v6 H6.pc e27' ch.2
     (fun j hj => hL j (List.mem_cons_of_mem _ hj)) (fun q hq => (G6 q hq).trans (kr q hq)) fr6
    refine ⟨w,1+1+12+6+6+8+ns,_,by simp only [List.length_cons];om,steps1.trans R,
     fun q hq => (G q hq).trans (G6 q hq),frw,?_⟩
    rw [pc,hR0,List.map_nil,List.nil_append]
    exact res'
  · rw [if_neg (by
     intro h;have:=congrArg BitVec.toNat h;rw [tnat (by om)] at this;exact hz this)] at H6
    obtain ⟨y,ys,hy⟩:∃ y ys,R'=y :: ys:=by
     cases hh:R' with
     | nil => rw [hh] at hz;exact absurd rfl hz
     | cons y ys => exact ⟨y,ys,rfl⟩
    obtain ⟨w,Rw,pw,rw',mw⟩:=s54_jmp_safe (off:=0x1ffc74#21) (tgt:=ad MB 51) (msub 278 1) rfl (by dc) v6 H6.pc
    refine ⟨w,1+1+12+6+6+8+1,_,by simp only [List.length_cons];om,steps1.trans Rw,
     fun q hq => (rw' q).trans (G6 q hq),fun a ha hn => (mw _).trans (fr6 a ha hn),.inr ⟨x,y,_,by rw [pc,hy];rfl,pw,?_,?_⟩⟩
    · show w.getMem _=_
      rw [mw,m6,if_pos rfl]
    · show w.getMem _=_
      rw [mw,m6,if_neg (by dc),if_pos rfl,hy]
      exact sub1 y (by have:=hR y (by rw [hy];exact List.mem_cons_self ..);om)
theorem rootS {nds:List (List Node)} {l r:PSt} {ul ur:List Nat} {s:MachineState} (I:RootIn nds l r ul ur s)
    (hpc:s.pc=ad MB 257) :
    ∃ w ns cs,ns ≤ 34*ul.length+10 /\ SafeSteps s54KgImage s ns cs w /\ RegsPreserved rtCl s w /\ Fr RtW s w /\
     ((pairsP 524288 l r ul ur=[] /\ w.pc=S54_PC_kg_finish) \/
      (∃ x y P,pairsP 524288 l r ul ur=(x,y) :: P /\ w.pc=ad MB 51 /\
         gw w 0x50058=W64 x /\ gw w 0x50078=W64 y)):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have E:=I.env
 have nd2:(s54T nds).Nd 2:=⟨le_rfl,by change 2 < 2*412;decide⟩
 have rm2:=(s54_room_le nds nd2).1
 obtain ⟨u2eq,u28,u2lo,u2hi⟩:=s54_ub_ok nds nd2
 obtain ⟨-,md2,-⟩:=s54_mod_ok nds nd2
 have k9:=I.r9
 have a9:∀ k,s.getReg .x9+W64 (64+8*k)=W64 (KG_SP69+64+8*k):=fun k => by
  rw [k9,add_nat];congr 1;om
 have rw0:∀ k,k < 8 -> s.getMem (W64 (KG_SP69+64+8*k))=s54W 1 k:=fun k hk =>
  rowW54 E (i:=2) (k:=k) (by dc) (by dc) hk
 obtain ⟨v1,H1,e28,m1⟩:=rS1 s hpc
 obtain ⟨v2,R2,p2,e5,g2,m2⟩:=callHead (k:=258) (w:=0x1d8000ef#32) (off:=0x1d8#21) (by dc) (by dc) rfl
  (by dc) v1 H1.pc
  (by rw [H1.regs .x9 (by dc),show (104#64:Word)=W64 (64+8*5) from rfl,a9]
      exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
  (by rw [H1.regs .x9 (by dc),show (120#64:Word)=W64 (64+8*7) from rfl,a9]
      exact ok_hi (by unfold KG_SP69;om) (by unfold KG_SP69 VM_HI;om) (by unfold KG_SP69;om))
 have mm:∀ a,v2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have ub2:v2.getReg .x5=W64 ((s54T nds).ub 2):=by
  rw [e5,e28,H1.regs .x9 (by dc),show (104#64:Word)=W64 (64+8*5) from rfl,
   show (120#64:Word)=W64 (64+8*7) from rfl,a9,a9,m1,m1,rw0 5 (by dc),rw0 7 (by dc)]
  rw [← u2eq,← s54T_w01 nds 1 7 (by dc)]
  congr 1
 have hU:∀ j ∈ ul,j < (s54T nds).room 2:=fun j hj => by have:=I.ul j hj;have:=I.l2;om
 obtain ⟨v3,H3,e27,m3⟩:=rS2 v2 p2 (by rw [ub2,tnat (by unfold S54_TAB_HI at u2hi;om)];exact u28)
  (by rw [ub2];have:=(s54_mod_ok nds nd2).1;exact ok_sub_lo (by om) (by unfold VM_LO;unfold S54_TAB_HI at u2hi;om))
 rw [ub2,mm,I.u2.1,wu_lo (by have:=hd1_lt hU;om) (by have:=hd1_rev_lt hU;om)] at e27
 have G3:∀ q ∉ rtCl,v3.getReg q=s.getReg q:=fun q hq => by
  rw [H3.regs q (fun h => hq (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;subst h;dc)),
   g2 q (fun h => hq (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl | rfl | rfl | rfl <;> dc)),
   H1.regs q (fun h => hq (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h;subst h;dc))]
 obtain ⟨w,ns,cs,hn,R,G,frw,res⟩:=rootL I ul v3 H3.pc e27 I.u2.2 I.ul G3
  (Fr.of_eq fun a => (m3 a).trans (mm a))
 exact ⟨w,1+6+1+ns,_,by om,((H1.run.trans R2).trans H3.run).trans R,fun q hq => (G q hq).trans (G3 q hq),frw,res⟩
theorem pick_val (st:PSt) (j:Nat):(st.pick j).val=(st.es.getD j default).v:=by
 cases st <;> rfl
theorem sub_ne {j:Nat} (h2:Sub 2 j) (h3:Sub 3 j):False:=by
 obtain ⟨a,ha⟩:=h2
 obtain ⟨b,hb⟩:=h3
 have p1:2*2 ^ a ≤ j:=by
  have:=(Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).1 (by om:2 ≤ j / 2 ^ a);om
 have p2:j < 3*2 ^ a:=by
  have:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).1 (by om:j / 2 ^ a < 3);om
 have q1:3*2 ^ b ≤ j:=by
  have:=(Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).1 (by om:3 ≤ j / 2 ^ b);om
 have q2:j < 4*2 ^ b:=by
  have:=(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).1 (by om:j / 2 ^ b < 4);om
 rcases Nat.lt_or_ge a b with h | h
 · have:2 ^ (a+1) ≤ 2 ^ b:=Nat.pow_le_pow_right (by dc) h
   rw [Nat.pow_succ] at this;om
 · rcases Nat.eq_or_lt_of_le h with rfl | h
   · om
   · have:2 ^ (b+1) ≤ 2 ^ a:=Nat.pow_le_pow_right (by dc) h
     rw [Nat.pow_succ] at this;om
theorem own_nowork {nds:List (List Node)} {j a:Nat} (hj:j < 824) (h:S54Own (s54T nds) j a) :
    ¬ (0x118000 ≤ a /\ a < 0x190000 \/ 0x58c000 ≤ a /\ a < 0x5b8000):=by
 rcases h with h | ⟨nd,h1 | h1 | h1⟩
 · simp only [Tab.sa] at h;om
 · have:=s54_eb_ok nds nd;simp only [S54_ENT_HI] at *;om
 · have:=s54_lb_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
 · have:=s54_ub_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
theorem chgB_keep {nds:List (List Node)} {i:Nat} {s u:MachineState} (h:S54ChgN (s54T nds) (Sub i) s u) {j a:Nat}
    (j1:1 ≤ j) (j2:j < 824) (hn:¬ Sub i j) (ha:S54Own (s54T nds) j a):gw u a=gw s a:=by
 obtain ⟨n1,n2⟩:=s54Own_scr nds j2 ha
 exact h a n2 n1 (own_nowork j2 ha) (s54_own_wrk nds j2 ha).2 fun j' h1 h2 hs ho => hn (by
  rw [s54T_sep nds j j' a j1 j2 h1 (by change j' < 2*412 at h2;om) ha ho];exact hs)
theorem chg_keep {nds:List (List Node)} {s u:MachineState} (h:S54ChgL (s54T nds) (Sub 1) s u) {a:Nat}
    (ha:a < 2 ^ 24) (hs:¬ Scr (s54T nds) a) (hnn:¬ (0x70000 ≤ a /\ a < 0x7ce00 /\ a % 128 < 8))
    (hn:∀ j,j < 824 -> ¬ S54Own (s54T nds) j a):gw u a=gw s a :=
 h a ha hs hnn fun j _ h2 _ => hn j (by change j < 2*412 at h2;om)
theorem lazy_chgB {nds:List (List Node)} {c:Ctx} {i i':Nat} {s u:MachineState} (h:S54ChgN (s54T nds) (Sub i) s u)
    {t:Tr} {k x rd:Nat} {st:PSt} (f:Fits (s54T nds) c t i' k x) (i2:2 ≤ i') (hd:∀ j,Sub i' j -> ¬ Sub i j)
    (la:S54LazyAt (s54T nds) s t i' rd st):S54LazyAt (s54T nds) u t i' rd st:=by
 refine S54LazyAt.mark (by om) (fun _ _ => i2) la fun j es hj => ?_
 obtain ⟨j1,j2,sj⟩:=S54AtE.nd f la hj
 change j < 2*412 at j2
 have kp:∀ a,S54Own (s54T nds) j a -> gw u a=gw s a:=fun a ha => chgB_keep h (by om) (by om) (hd j sj) ha
 refine ⟨fun z hz => kp _ (.inl ⟨by om,by omega⟩),fun hj2 => ?_⟩
 have ndj:(s54T nds).Nd j:=⟨hj2,j2⟩
 obtain ⟨rd',N⟩:=S54LazyAt.node (by om) la hj hj2
 have rm:=N.room
 obtain ⟨-,mo1,mo2,-⟩:=s54_mod_ok nds ndj
 have hbt:(s54T nds).bt j=s54Mod j:=rfl
 exact ⟨fun y hy => ⟨kp _ (.inr ⟨ndj,.inl ⟨by om,by omega⟩⟩),kp _ (.inr ⟨ndj,.inl ⟨by om,by omega⟩⟩),
  .inl (kp _ (.inr ⟨ndj,.inl ⟨by om,by omega⟩⟩))⟩,
  fun y hy => kp _ (.inr ⟨ndj,.inr (.inl ⟨by om,by omega⟩)⟩)⟩
theorem entT_top {nds:List (List Node)} {s:MachineState} {i:Nat} (hi:2 ≤ i) {st:PSt} (h:EntT (s54T nds) s i st) :
    EntsAt s ((s54T nds).eb i) st.es /\ st.es.length ≤ (s54T nds).room i:=by
 cases st with
 | tip es => exact h
 | join es l r _ _ => exact h.1 (by om)
theorem ents_chgB {nds:List (List Node)} {i j:Nat} {s u:MachineState} (h:S54ChgN (s54T nds) (Sub i) s u)
    (j2:2 ≤ j) (j3:j < 824) (hn:¬ Sub i j) {es:List PEnt} (he:EntsAt s ((s54T nds).eb j) es)
    (hl:es.length ≤ (s54T nds).room j):EntsAt u ((s54T nds).eb j) es:=fun y hy => by
 have ndj:(s54T nds).Nd j:=⟨j2,by change j < 2*412;omega⟩
 have kp:∀ z < 24,gw u ((s54T nds).eb j+24*y+z)=gw s ((s54T nds).eb j+24*y+z):=fun z hz =>
  chgB_keep h (by om) j3 hn (.inr ⟨ndj,.inl ⟨by om,by omega⟩⟩)
 have e:=he y hy
 unfold EntAt Val Sr.lw at e ⊢
 have k0:=kp 0 (by dc);have k8:=kp 8 (by dc);have k16:=kp 16 (by dc)
 simp only [Nat.add_zero] at k0
 simp only [gw] at k0 k8 k16
 rw [k0,k8,k16];exact e
theorem chain_keep {f:Nat} {s u:MachineState} {eb:Nat} :
    ∀ {L:List Nat},(∀ j ∈ L,gw u (eb+24*j+16)=gw s (eb+24*j+16)) -> Chain f s eb L -> Chain f u eb L
 | [],_,_ => trivial
 | j :: L,h,⟨c1,c2⟩ => ⟨by unfold fld Sr.lw at c1 ⊢;rw [show u.getMem _=s.getMem _ from h j (List.mem_cons_self ..)];exact c1,
     chain_keep (fun j' hj => h j' (List.mem_cons_of_mem _ hj)) c2⟩
theorem bkt2_chgB {nds:List (List Node)} {s u:MachineState} (h:S54ChgN (s54T nds) (Sub 3) s u) {us:List Nat}
    (hb:Bkt 48 s ((s54T nds).ub 2) ((s54T nds).eb 2) us) (hl:∀ j ∈ us,j < (s54T nds).room 2) :
    Bkt 48 u ((s54T nds).ub 2) ((s54T nds).eb 2) us:=by
 have nd2:(s54T nds).Nd 2:=⟨le_rfl,by change 2 < 2*412;decide⟩
 have n23:¬ Sub 3 2:=fun h => sub_ne (Sub.reflZ 2) h
 obtain ⟨mo1,mo2,-⟩:=s54_mod_ok nds nd2
 refine ⟨?_,chain_keep (fun j hj => chgB_keep h (by dc) (by dc) n23
  (.inr ⟨nd2,.inl ⟨by om,by have:=hl j hj;omega⟩⟩)) hb.2⟩
 exact (show u.getMem _=s.getMem _ from chgB_keep h (by dc) (by dc) n23
  (.inr ⟨nd2,.inr (.inr ⟨le_rfl,by omega⟩)⟩)).trans hb.1
def Post (t:MachineState) (top:Option (VT × VT)):Prop :=
 t.pc=S54_PC_kg_finish /\ t.getReg .x3=0x1000#64 /\
 t.getReg .x19=0x50000#64 /\ t.getReg .x21=5#64 /\
 t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
 t.getMem 0x50040#64=nodeLo0 ((top.map nodesOf).getD (0,0)).1 /\
 t.getMem 0x50048#64=nodeLo1 ((top.map nodesOf).getD (0,0)).1 /\
 t.getMem 0x50060#64=nodeLo0 ((top.map nodesOf).getD (0,0)).2 /\
 t.getMem 0x50068#64=nodeLo1 ((top.map nodesOf).getD (0,0)).2 /\
 nodeHiBit ((top.map nodesOf).getD (0,0)).1=0 /\
 nodeHiBit ((top.map nodesOf).getD (0,0)).2=0
def Z4 (s:MachineState):Prop:=gw s 0x50040=0#64 /\ gw s 0x50048=0#64 /\ gw s 0x50060=0#64 /\ gw s 0x50068=0#64
theorem Z4.fr {A:Nat -> Prop} {s u:MachineState} (z:Z4 s) (fr:Fr A s u)
    (hA:∀ a,A a -> a ≠ 0x50040 /\ a ≠ 0x50048 /\ a ≠ 0x50060 /\ a ≠ 0x50068):Z4 u :=
 ⟨(fr _ (by dc) fun h => (hA _ h).1 rfl).trans z.1,(fr _ (by dc) fun h => (hA _ h).2.1 rfl).trans z.2.1,
  (fr _ (by dc) fun h => (hA _ h).2.2.1 rfl).trans z.2.2.1,(fr _ (by dc) fun h => (hA _ h).2.2.2 rfl).trans z.2.2.2⟩
theorem pickP {nds:List (List Node)} {l r:PSt} {x1 x2:Nat} {s:MachineState} (E:SEnv nds s) (hpc:s.pc=ad MB 51)
    (e2:EntsAt s ((s54T nds).eb 2) l.es) (e3:EntsAt s ((s54T nds).eb 3) r.es)
    (h1:x1 < l.es.length) (h2:x2 < r.es.length) (l2:l.es.length ≤ (s54T nds).room 2) (l3:r.es.length ≤ (s54T nds).room 3)
    (s2:gw s 0x50058=W64 x1) (s3:gw s 0x50078=W64 x2) :
    ∃ t n c,n ≤ 25000 /\ SafeSteps s54KgImage s n c t /\ Post t (some (l.pick x1,r.pick x2)):=by
 have P:PK0 nds x1 x2 (l.es.getD x1 default) (r.es.getD x2 default) s :=
  ⟨E.s3,E.s4,E.s2,E.tab,e2 x1 h1,e3 x2 h2,by om,by omega⟩
 obtain ⟨t,n,c,hn,R,pc,g,m,a1,a2,a3,a4⟩:=pickS P hpc E.sp s2 s3
 have k:∀ a,a < 0x50040 -> gw t a=gw s a:=fun a ha => m a (by om) (.inl ha)
 refine ⟨t,n,c,hn,R,pc,(g _ (by dc)).trans E.gp,(g _ (by dc)).trans E.s3,(g _ (by dc)).trans E.s5,
  (k 0x1008 (by dc)).trans E.z8,(k 0x1030 (by dc)).trans E.z48,(k 0x1038 (by dc)).trans E.z56,?_,?_,?_,?_,?_,?_⟩
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact a1
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact a2
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact a3
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact a4
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact (e2 x1 h1).1.2.2
 · simp only [Option.map_some,Option.getD_some,nodesOf,pick_val];exact (e3 x2 h2).1.2.2
def HiEq (s u:MachineState):Prop:=∀ a,0x110000 ≤ a -> a < S54_TAB_HI -> gw u a=gw s a
theorem HiEq.of_eq {s u:MachineState} (h:∀ a,u.getMem a=s.getMem a):HiEq s u:=fun _ _ _ => h _
theorem HiEq.of_fr {A:Nat -> Prop} {s u:MachineState} (h:Fr A s u) (hA:∀ a,A a -> a < 0x110000):HiEq s u :=
 fun a h1 h2 => h a (by unfold S54_TAB_HI at h2;om) fun x => by have:=hA a x;om
theorem HiEq.trans {s t u:MachineState} (h:HiEq s t) (h':HiEq t u):HiEq s u:=fun a h1 h2 => (h' a h1 h2).trans (h a h1 h2)
theorem ents_hi {nds:List (List Node)} {s u:MachineState} (h:HiEq s u) {j:Nat} (nd:(s54T nds).Nd j)
    {es:List PEnt} (he:EntsAt s ((s54T nds).eb j) es) (hl:es.length ≤ (s54T nds).room j) :
    EntsAt u ((s54T nds).eb j) es:=fun y hy => by
 obtain ⟨-,-,e1,e2⟩:=s54_eb_ok nds nd
 have kp:∀ z < 24,gw u ((s54T nds).eb j+24*y+z)=gw s ((s54T nds).eb j+24*y+z):=fun z hz =>
  h _ (by om) (by unfold S54_ENT_HI at e2;unfold S54_TAB_HI;om)
 have e:=he y hy
 unfold EntAt Val Sr.lw at e ⊢
 have k0:=kp 0 (by dc);have k8:=kp 8 (by dc);have k16:=kp 16 (by dc)
 simp only [Nat.add_zero] at k0
 simp only [gw] at k0 k8 k16
 rw [k0,k8,k16];exact e
theorem len_le {L:List Nat} {N:Nat} (hd:L.Nodup) (h:∀ x ∈ L,x < N):L.length ≤ N:=by
 have:=(hd.subperm (l₂:=List.range N) fun x hx => List.mem_range.2 (h x hx)).length_le
 simpa using this
theorem bkt_mem {f:Nat} {s u:MachineState} (h:∀ a,u.getMem a=s.getMem a) {a eb:Nat} {L:List Nat}
    (hb:Bkt f s a eb L):Bkt f u a eb L :=
 ⟨(h _).trans hb.1,chain_keep (fun _ _ => h _) hb.2⟩
theorem bkts_mem {f:Nat} {s u:MachineState} (h:∀ a,u.getMem a=s.getMem a) {a eb m n:Nat} {es:List PEnt}
    {L:List Nat} (hL:∀ j ∈ L,j < n) (hb:S54Bkts f s a eb m es L):S54Bkts f u a eb m es L :=
 S54Bkts.frameZ (fun _ _ => h _) (fun _ _ => h _) hL hb
theorem Z4.out {nds:List (List Node)} {s u:MachineState} (z:Z4 s) (h:MemEqOutside (S54Wr (s54T nds)) s u):Z4 u:=by
 have k:∀ a,0x50000 ≤ a -> a < 0x70000 -> gw u a=gw s a:=fun a h1 h2 => h _ fun rng hr => by
  rw [tnat (by om)]
  simp only [S54Wr,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp only [s54T,S54_SP_F,KG_SP69,S54_TAB_HI] <;> om
 exact ⟨(k _ (by dc) (by dc)).trans z.1,(k _ (by dc) (by dc)).trans z.2.1,
  (k _ (by dc) (by dc)).trans z.2.2.1,(k _ (by dc) (by dc)).trans z.2.2.2⟩
theorem Z4.eq {s u:MachineState} (z:Z4 s) (h:∀ a,u.getMem a=s.getMem a):Z4 u :=
 ⟨(h _).trans z.1,(h _).trans z.2.1,(h _).trans z.2.2.1,(h _).trans z.2.2.2⟩
theorem post_none {nds:List (List Node)} {w:MachineState} (E:SEnv nds w) (z:Z4 w) (hpc:w.pc=S54_PC_kg_finish) :
    Post w none:=by
 obtain ⟨n0,n1,nh⟩:=node_zero
 refine ⟨hpc,E.gp,E.s3,E.s5,E.z8,E.z48,E.z56,?_,?_,?_,?_,?_,?_⟩ <;>
  simp only [Option.map_none,Option.getD_none]
 exacts [z.1.trans n0.symm,z.2.1.trans n1.symm,z.2.2.1.trans n0.symm,z.2.2.2.trans n1.symm,nh,nh]
theorem sub64:W64 (KG_SP69+64)+18446744073709551552#64=W64 KG_SP69:=by
 apply BVE
 have:KG_SP69=16776496:=rfl
 rw [this];dc
theorem phase2 {cL:Nat} {W:Tr -> Nat -> Nat} (hB:S54BatchTop' W cL) {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c)
    {β n k:Nat} {tl tr:Tr} (f:Fits (s54T nds) c (.join β n tl tr) 1 k 0) {l r:PSt} {st:Nat}
    {q:List (Nat × Nat)} {u:MachineState} (E:SEnv nds u) (hpc:u.pc=ad MB 79)
    (la:S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] l r st q))
    (el:l.es.length=(st+1) / 2) (er:r.es.length=st / 2) (evl:Even tl l) (evr:Even tr r)
    (pdl:Pd tl l) (pdr:Pd tr r) (mz:MarkZ u) (z:Z4 u) :
    AmtS u (do
        let (l',_,ul) ← batchP c tl (k - 1) 0 l
        let (r',_,ur) ← batchP c tr (k - 1) 1 r
        pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1,r'.pick p.2)))
     ((W tl 2 - cL*tot l)+(W tr 3 - cL*tot r)+1000000) fun w y κ m =>
      Post w y /\ m+tot l+tot r ≤ tl.hardAt+tr.hardAt:=by
 have hβ:β=524288:=by rw [← f.2.2.2.1];exact mod2
 subst hβ
 have fl:Fits (s54T nds) c tl 2 (k - 1) 0:=f.2.2.2.2.2.1
 have fr':Fits (s54T nds) c tr 3 (k - 1) 1:=f.2.2.2.2.2.2
 have nd2:(s54T nds).Nd 2:=⟨le_rfl,by change 2 < 2*412;decide⟩
 have nd3:(s54T nds).Nd 3:=⟨by dc,by change 3 < 2*412;decide⟩
 have rm2:=(s54_room_le nds nd2).1
 obtain ⟨u1,H1,a8,a9,m1⟩:=gS1 u hpc
 rw [if_neg (by rw [E.s4];dc)] at H1
 obtain ⟨u2,H2,b8,b9,m2⟩:=gS2 u1 H1.pc
 have mm2:∀ a,u2.getMem a=u.getMem a:=fun a => (m2 a).trans (m1 a)
 have E2:SEnv nds u2:=E.keepC (cl:=[.x8,.x9]) (H1.regs.trans H2.regs (by simp) (by simp)) (by dc) mm2
 have A2:AtN (s54T nds) u2 2:=⟨by rw [b8,a8];rfl,by rw [b9,a9,E.sp];rfl⟩
 have la2:S54LazyAt (s54T nds) u2 tl 2 l.es.length l:=by
  have h:=la.2.2.2.2.2.1
  rw [show min ((st+1) / 2) l.es.length=l.es.length by om] at h
  exact lazy_fr (A:=fun _ => False) (Fr.of_eq mm2) (fun _ h => h.elim) fl (by dc) (fun _ _ => le_rfl) h
 have mz2:MarkZ u2:=fun i hi => (mm2 _).trans (mz i hi)
 refine (AmtS.steps (k1:=6) (K:=(W tl 2 - cL*tot l)+(W tr 3 - cL*tot r)+999994) (H1.run.trans H2.run) le_rfl ?_).mono (by om) fun _ _ _ _ _ h => h
 refine AmtS.bind (hB nds c tl 2 (k - 1) 0 l u2 plain le_rfl fl E2 H2.pc A2 mz2 la2 evl pdl) (by om) ?_
 rintro t ⟨l',nl,ul⟩ κ2 m2' hκ2 ⟨Et,gt,ot,cht,pct,At,mzt,ent,use,nodup,ulb,nll,hm2,hk2⟩
 have n23:∀ j,Sub 3 j -> ¬ Sub 2 j:=fun j h3 h2 => sub_ne h2 h3
 obtain ⟨t1,T1,c8,mt1⟩:=uS1 t pct
 rw [if_pos (by rw [At.1];dc)] at T1
 have At1:AtN (s54T nds) t1 3:=⟨by rw [c8,At.1];rfl,by rw [T1.keep .x9,At.2];rfl⟩
 have Et1:SEnv nds t1:=Et.keepC T1.regs (by dc) mt1
 have la3:S54LazyAt (s54T nds) t1 tr 3 r.es.length r:=by
  have h:=la.2.2.2.2.2.2
  rw [show min (st / 2) r.es.length=r.es.length by om] at h
  have h2:=lazy_fr (A:=fun _ => False) (Fr.of_eq mm2) (fun _ h => h.elim) fr' (by dc) (fun _ _ => by dc) h
  have h3:=lazy_chgB cht fr' (by dc) n23 h2
  exact lazy_fr (A:=fun _ => False) (Fr.of_eq mt1) (fun _ h => h.elim) fr' (by dc) (fun _ _ => by dc) h3
 have mzt1:MarkZ t1:=fun i hi => (mt1 _).trans (mzt i hi)
 refine (AmtS.steps (k1:=3) (K:=(W tl 2 - cL*tot l)+(W tr 3 - cL*tot r)+999994 - κ2 - 3) T1.run le_rfl ?_).mono
  (by om) fun _ _ _ _ _ h => h
 refine AmtS.bind (hB nds c tr 3 (k - 1) 1 r t1 plain (by dc) fr' Et1 T1.pc At1 mzt1 la3 evr pdr) (by om) ?_
 rintro v ⟨r',nr,ur⟩ κ3 m3' hκ3 ⟨Ev,gv,ov,chv,pcv,Av,mzv,env,usev,nodupv,urb,nrl,hm3,hk3⟩
 obtain ⟨v1,V1,d8,mv1⟩:=uS1 v pcv
 rw [if_neg (by rw [Av.1];dc)] at V1
 obtain ⟨v2,V2,e8',e9',mv2⟩:=uS2 v1 V1.pc
 rw [if_pos (by rw [d8,Av.1];dc)] at V2
 have mmv:∀ a,v2.getMem a=v.getMem a:=fun a => (mv2 a).trans (mv1 a)
 have Ev2:SEnv nds v2:=Ev.keepC (cl:=[.x5,.x8,.x9]) (V1.regs.trans V2.regs (by simp) (by simp)) (by dc) mmv
 obtain ⟨e2t,l2t⟩:=entT_top (by dc) ent
 obtain ⟨e3v,l3v⟩:=entT_top (by dc) env
 have ulb':∀ j ∈ ul,j < (s54T nds).room 2:=fun j hj => by have:=ulb j hj;om
 have u2t:Bkt 48 t ((s54T nds).ub 2) ((s54T nds).eb 2) ul:=by
  have h:=use;unfold S54UseB at h;rwa [if_pos (by dc)] at h
 have u3v:S54Bkts 48 v ((s54T nds).ub 3) ((s54T nds).eb 3) ((s54T nds).bt 3) r'.es ur:=by
  have h:=usev;unfold S54UseB at h;rwa [if_neg (by dc)] at h
 have n32:¬ Sub 3 2:=fun h => sub_ne (Sub.reflZ 2) h
 have I:RootIn nds l' r' ul ur v2 :=
  ⟨Ev2,by rw [e8',d8,Av.1];dc,by rw [e9',V1.keep .x9,Av.2,show (s54T nds).row 3=KG_SP69+64 from rfl];exact sub64,
   ents_hi (HiEq.of_eq mmv) nd2 (ents_chgB chv (by dc) (by dc) n32 (ents_hi (HiEq.of_eq mt1) nd2 e2t l2t) l2t) l2t,
   ents_hi (HiEq.of_eq mmv) nd3 e3v l3v,l2t,l3v,
   bkt_mem mmv (bkt2_chgB chv (bkt_mem mt1 u2t) ulb'),bkts_mem mmv urb u3v,ulb,urb⟩
 obtain ⟨w,ns,cs,hns,Rw,gw',frw,res⟩:=rootS I V2.pc
 have ull:ul.length ≤ 22528:=(len_le nodup ulb').trans rm2
 have Ew:SEnv nds w:=Ev2.fr (fun q hq => gw' q (by revert q;dc)) frw
  (fun a h => by unfold RtW at h;unfold EnvZ;om)
 have steps:SafeSteps s54KgImage v (3+5+ns) _ w:=(V1.run.trans V2.run).trans Rw
 rcases res with ⟨hp,pw⟩ | ⟨x,y,P,hp,pw,sx,sy⟩
 · refine (AmtS.steps (k1:=3+5+ns) (K:=0) steps le_rfl (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
   rw [hp]
   refine ⟨post_none Ew ?_ pw,by omega⟩
   have z1:=(z.eq mm2).out (nds:=nds) ot
   have z2:=((z1.eq mt1).out (nds:=nds) ov).eq mmv
   exact z2.fr frw (fun a h => by unfold RtW at h;om)
 · have hx:x ∈ ul /\ y ∈ ur:=pairs_mem (p:=(x,y)) (by rw [hp];exact List.mem_cons_self ..)
   have HE:=HiEq.of_fr frw (fun a h => by unfold RtW at h;om)
   obtain ⟨t',n',c',hn',R',post⟩:=pickP Ew pw (ents_hi HE nd2 I.e2 I.l2) (ents_hi HE nd3 I.e3 I.l3)
    (ulb x hx.1) (urb y hx.2) I.l2 I.l3 sx sy
   refine (AmtS.steps (k1:=3+5+ns+n') (K:=0) (steps.trans R') le_rfl (AmtS.pure ?_)).mono (by om)
    fun _ _ _ _ _ h => h
   rw [hp]
   exact ⟨post,by omega⟩
theorem atE_self:∀ (st:PSt) (i:Nat),S54AtE st i i st.es
 | .tip _,_ => ⟨rfl,rfl⟩
 | .join ..,_ => .inl ⟨rfl,rfl⟩
theorem ents_fr {nds:List (List Node)} {A:Nat -> Prop} {s u:MachineState} (h:Fr A s u)
    (hA:∀ a,A a -> ¬ (a % 8=0 /\ 0x190000 ≤ a /\ a < S54_ENT_HI)) {j:Nat} (nd:(s54T nds).Nd j)
    {es:List PEnt} (he:EntsAt s ((s54T nds).eb j) es) (hl:es.length ≤ (s54T nds).room j) :
    EntsAt u ((s54T nds).eb j) es:=fun y hy => by
 obtain ⟨-,e8,e1,e2⟩:=s54_eb_ok nds nd
 have kp:∀ z,z % 8=0 -> z < 24 -> gw u ((s54T nds).eb j+24*y+z)=gw s ((s54T nds).eb j+24*y+z):=fun z h8 hz =>
  h _ (by unfold S54_ENT_HI at e2;om) fun x => hA _ x ⟨by om,by om,by omega⟩
 have e:=he y hy
 unfold EntAt Val Sr.lw at e ⊢
 have k0:=kp 0 (by dc) (by dc);have k8:=kp 8 (by dc) (by dc);have k16:=kp 16 (by dc) (by dc)
 simp only [Nat.add_zero] at k0
 simp only [gw] at k0 k8 k16
 rw [k0,k8,k16];exact e
theorem markZ_fr {A:Nat -> Prop} {s u:MachineState} (h:Fr A s u) (hA:∀ a,A a -> ¬ (0x124000 ≤ a /\ a < 0x130000))
    (mz:MarkZ s):MarkZ u:=fun i hi => by
 have:aMK=0x124000:=rfl
 exact (h _ (by om) fun x => hA _ x ⟨by om,by omega⟩).trans (mz i hi)
def topB (cL c0:Nat) (W:Tr -> Nat -> Nat) (tl tr:Tr):Nat :=
 11+(cL*(tl.hardAt+tr.hardAt)+c0)+W tl 2+W tr 3+20000000
theorem fillS {cL:Nat} {W:Tr -> Nat -> Nat} (hB:S54BatchTop' W cL) {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c)
    {β n k:Nat} {tl tr:Tr} (f:Fits (s54T nds) c (.join β n tl tr) 1 k 0) {l r:PSt} {st:Nat}
    {q:List (Nat × Nat)} {u:MachineState} (E:SEnv nds u)
    (la:S54LazyAt (s54T nds) u (.join β n tl tr) 1 0 (.join [] l r st q))
    (el:l.es.length=(st+1) / 2) (er:r.es.length=st / 2) (evl:Even tl l) (evr:Even tr r)
    (pdl:Pd tl l) (pdr:Pd tr r) (mz:MarkZ u) (z:Z4 u)
    (hpc:match q with
     | [] => u.pc=ad MB 79
     | p :: _ => u.pc=ad MB 36 /\ u.getReg .x9=W64 KG_SP69 /\
         u.getReg .x10=W64 p.1 /\ u.getReg .x11=W64 p.2) :
    AmtS u (match q,l.twins || r.twins with
        | p :: _,false => pure (some (l.pick p.1,r.pick p.2))
        | _,_ => do
            let (l',_,ul) ← batchP c tl (k - 1) 0 l
            let (r',_,ur) ← batchP c tr (k - 1) 1 r
            pure ((pairsP β l' r' ul ur).head?.map fun p => (l'.pick p.1,r'.pick p.2)))
     ((W tl 2 - cL*tot l)+(W tr 3 - cL*tot r)+19000000) fun w y κ m =>
      Post w y /\ m+tot l+tot r ≤ tl.hardAt+tr.hardAt:=by
 have fl:Fits (s54T nds) c tl 2 (k - 1) 0:=f.2.2.2.2.2.1
 have fr':Fits (s54T nds) c tr 3 (k - 1) 1:=f.2.2.2.2.2.2
 have nd2:(s54T nds).Nd 2:=⟨le_rfl,by change 2 < 2*412;decide⟩
 have nd3:(s54T nds).Nd 3:=⟨by dc,by change 3 < 2*412;decide⟩
 have tl1:=Top.tot_hard evl
 have tr1:=Top.tot_hard evr
 cases q with
 | nil =>
  exact (phase2 hB plain f E hpc la el er evl evr pdl pdr mz z).mono (by om) fun _ _ _ _ _ h => h
 | cons p q =>
  obtain ⟨hpc,r9,r10,r11⟩:=hpc
  have k19:=E.s3
  obtain ⟨u1,H1,m1⟩:=tS u hpc (by rw [k19];exact okW (by dc) (by dc)) (by rw [k19];exact okW (by dc) (by dc))
  rw [k19,r10,r11] at m1
  have fr1:Fr RtW u u1:=fun a ha hn => by
   have hn':¬ (a=0x50058 \/ a=0x50078):=hn
   rw [show gw u1 a=u1.getMem (W64 a) from rfl,m1,if_neg (by rw [show (0x50000#64:Word)+120#64=W64 0x50078 from rfl,ofNat_inj ha (by dc)];om),
    if_neg (by rw [show (0x50000#64:Word)+88#64=W64 0x50058 from rfl,ofNat_inj ha (by dc)];om)]
  obtain ⟨u2,H2,a8,a27,m2⟩:=twA u1 H1.pc
  have fr2:Fr RtW u u2:=fun a ha hn => (m2 _).trans (fr1 a ha hn)
  have E2:SEnv nds u2:=E.fr (fun q hq => (H2.regs q (by revert q;dc)).trans (H1.regs q (by simp))) fr2
   (fun a h => by unfold RtW at h;unfold EnvZ;om)
  have la2:=lazy_fr fr2 (fun a h => by unfold RtW at h;unfold OwnZ S54_TAB_LO S54_TAB_HI S54_ENT_HI;om) f le_rfl (fun _ h => by cases h) la
  have L2:LvP u2 2:=⟨1,le_rfl,by rw [a27];rfl,by rw [H2.keep .x9,H1.keep .x9,r9],by dc,by decide⟩
  have sm:∀ j es,S54AtE (.join [] l r st (p :: q)) 1 j es -> 2 ≤ j -> es.length ≤ Top.cc (s54T nds) j:=by
   rintro j es (⟨rfl,-⟩ | h | h) j2
   · om
   · exact s54_small_of fl le_rfl evl j es h
   · exact s54_small_of fr' (by dc) evr j es h
  obtain ⟨v,ns,cs,hns,R,G,Ev,res⟩:=tw_loop f sm 822 2 u2 rfl le_rfl E2 la2 H2.pc (by rw [a8]) L2
  have hns':=twB_le
  have pq:=la.2.2.2.2.1 p (List.mem_cons_self ..)
  rcases res with ⟨pv,frv,nd⟩ | ⟨pv,lav,frv,j,es,j2,hj,nd⟩
  ·
   have tw:(l.twins || r.twins)=false:=by
    rw [Bool.or_eq_false_iff,s54_twins_iff l 2,s54_twins_iff r 3]
    refine ⟨fun j es h => ?_,fun j es h => ?_⟩
    · obtain ⟨a1,a2,-⟩:=S54AtE.nd fl la.2.2.2.2.2.1 h
      exact nd j a1 (by change j < 2*412 at a2;om) es (.inr (.inl h))
    · obtain ⟨a1,a2,-⟩:=S54AtE.nd fr' la.2.2.2.2.2.2 h
      exact nd j (by om) (by change j < 2*412 at a2;om) es (.inr (.inr h))
   rw [tw]
   obtain ⟨rd2,N2⟩:=S54LazyAt.node le_rfl la (.inr (.inl (atE_self l 2))) le_rfl
   obtain ⟨rd3,N3⟩:=S54LazyAt.node le_rfl la (.inr (.inr (atE_self r 3))) (by dc)
   have hA:∀ a,TwS a -> ¬ (a % 8=0 /\ 0x190000 ≤ a /\ a < S54_ENT_HI):=fun a h => by
    unfold TwS S54_SP_F KG_SP69 at h;unfold S54_ENT_HI at *;om
   have hR:∀ a,RtW a -> ¬ (a % 8=0 /\ 0x190000 ≤ a /\ a < S54_ENT_HI):=fun a h => by unfold RtW at h;om
   have e2:=ents_fr frv hA nd2 (ents_fr fr2 hR nd2 N2.ents N2.room) N2.room
   have e3:=ents_fr frv hA nd3 (ents_fr fr2 hR nd3 N3.ents N3.room) N3.room
   have s2:gw v 0x50058=W64 p.1 :=
    (frv _ (by dc) (by unfold TwS S54_SP_F KG_SP69;om)).trans ((m2 _).trans (by
     show u1.getMem _=_
     rw [m1,if_neg (by dc),if_pos (by dc)]))
   have s3:gw v 0x50078=W64 p.2 :=
    (frv _ (by dc) (by unfold TwS S54_SP_F KG_SP69;om)).trans ((m2 _).trans (by
     show u1.getMem _=_
     rw [m1,if_pos (by dc)]))
   obtain ⟨t,n',c',hn',R',post⟩:=pickP Ev pv e2 e3 pq.1 pq.2 N2.room N3.room s2 s3
   refine (AmtS.steps (k1:=2+2+ns+n') (K:=0) (((H1.run.trans H2.run).trans R).trans R') le_rfl
    (AmtS.pure ⟨post,by omega⟩)).mono (by om) fun _ _ _ _ _ h => h
  ·
   have tw:(l.twins || r.twins)=true:=by
    by_contra h
    have h':(l.twins || r.twins)=false:=by simpa using h
    rw [Bool.or_eq_false_iff,s54_twins_iff l 2,s54_twins_iff r 3] at h'
    rcases hj with ⟨rfl,-⟩ | h | h
    · om
    · exact nd (h'.1 j es h)
    · exact nd (h'.2 j es h)
   rw [tw]
   have mzv:MarkZ v:=markZ_fr frv (fun a h => by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI at h;om)
    (markZ_fr fr2 (fun a h => by unfold RtW at h;om) mz)
   have zv:Z4 v:=(z.fr fr2 (fun a h => by unfold RtW at h;om)).fr frv
    (fun a h => by unfold TwD TwS S54_SP_F KG_SP69 S54_ENT_HI at h;om)
   refine (AmtS.steps (k1:=2+2+ns) ((H1.run.trans H2.run).trans R) le_rfl
    ((phase2 hB plain f Ev pv lav el er evl evr pdl pdr mzv zv).mono le_rfl fun _ _ _ _ _ h => h)).mono (by om)
    fun _ _ _ _ _ h => h
theorem s54_ms_search_of' {cL c0 cB:Nat} {W:Tr -> Nat -> Nat} (hL:S54LazyTop' cL c0) (hB:S54BatchTop' W cB)
    (hW:S54BudgetOK cL c0 W):S54MsSpec2:=by
 intro seed lv s hOut hpc hsp hgp htab hstg hz8 hz48 hz56 hz1 hz2
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have F:=s54T_fits lv.1 fun lf h => (hstg lf h).1
 obtain ⟨β,n,tl,tr,hsh⟩:∃ β n tl tr,htShape 3=.join β n tl tr:=by
  cases h:htShape 3 with
  | tip r => rw [h] at F;exact absurd F.1 (by rw [s54T_tip0];dc)
  | join β n tl tr => exact ⟨β,n,tl,tr,rfl⟩
 rw [hsh] at F
 rw [hsh]
 obtain ⟨hb1,hb2⟩:=hW β n tl tr hsh
 obtain ⟨s1,H1,e2,e9,e18,e19,e20,e21,e23,e22,e8,e24,m1⟩:=enS s hpc
  (by rw [hsp];exact ok_hi (a:=0xfffd30) (by dc) (by dc) (by dc))
  (by rw [hsp];exact ok_hi (a:=0xfffd38) (by dc) (by dc) (by dc))
 have t0:s.getMem 0xfffd30#64=412#64:=(htab 0 (by dc)).trans (by dc)
 have t1:s.getMem (0xfffd30#64+8#64)=5#64:=(htab 1 (by dc)).trans (by dc)
 rw [hsp] at e2 e9 e20 e21 e23
 rw [t0] at e20 e23
 rw [t1] at e21
 have E1:SEnv lv.1 s1 :=
  ⟨e2.trans (by dc),(H1.keep .x3).trans hgp,e18,e19,e20,e21,e22,e23.trans (by dc),
   fun i hi => (m1 _).trans (htab i hi),TipStaged128.frame hstg fun a _ _ _ => m1 _,
   (m1 _).trans hz8,(m1 _).trans hz48,(m1 _).trans hz56⟩
 have la1:=s54_lazy_init (s:=s1) (fun a h1 h2 => (m1 a).trans (hz2 a (by om) (by unfold S54_TAB_HI at h2;om))) F
 have mz1:MarkZ s1:=fun i hi => by
  have:aMK=0x124000:=rfl
  exact (m1 _).trans (hz2 _ (by rw [tnat (by om)];om) (by rw [tnat (by om)];om))
 have z1:Z4 s1:=⟨(m1 _).trans (hz1 _ (by dc) (by dc)),(m1 _).trans (hz1 _ (by dc) (by dc)),
  (m1 _).trans (hz1 _ (by dc) (by dc)),(m1 _).trans (hz1 _ (by dc) (by dc))⟩
 have A:AmtS s (searchP (htCtx 3 0 lv.1) (.join β n tl tr) (htHeight 3)) (topB cL c0 W tl tr)
     fun t top κ m => Post t top /\ m ≤ tl.hardAt+tr.hardAt:=by
  refine (AmtS.steps (k1:=11) (K:=topB cL c0 W tl tr - 11) H1.run le_rfl ?_).mono (by unfold topB;om)
   fun _ _ _ _ _ h => h
  unfold searchP
  refine AmtS.bind ((hL lv.1 _ β n tl tr _ s1 (plain_ht 3 0 lv.1) F E1 H1.pc e8 (e9.trans rfl) (e24.trans rfl) la1).inv
   (top_pd _ β n _ tl tr _ 0 1)) (by unfold topB;om) ?_
  rintro u ⟨ok,⟨l,r,st,q⟩⟩ κ1 m1' hκ1 ⟨⟨Eu,gu,ou,chu,lau,el,er,evl,evr,hm,hκ,hpcu⟩,pd⟩
  have tl1:=Top.tot_hard evl
  have tr1:=Top.tot_hard evr
  have mzu:MarkZ u:=fun i hi => by
   have:aMK=0x124000:=rfl
   refine (chg_keep chu (by om) (by unfold Scr;simp only [s54T,S54_SP_F,KG_SP69];om) (by om) fun j hj ho => ?_).trans (mz1 i hi)
   exact own_nowork hj ho (.inl ⟨by om,by omega⟩)
  have zu:Z4 u:=z1.out ou
  exact (fillS hB (plain_ht 3 0 lv.1) F Eu lau el er evl evr pd.2.1 pd.2.2 mzu zu (by cases q <;> exact hpcu)).mono (by unfold topB;om)
   fun _ _ _ _ _ ⟨p,h⟩ => ⟨p,by omega⟩
 refine A.conseq (by unfold topB KG_SR_STEPS;om) fun t top c ⟨k,hk,hs,p,hm⟩ _ => ?_
 obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13⟩:=p
 exact ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,by unfold KG_SR_BL;omega⟩
theorem s54_budget_of {cL c0:Nat}
    (hL:∀ β n tl tr,htShape 3=.join β n tl tr -> cL*(tl.hardAt+tr.hardAt)+c0 ≤ 300000000) :
    S54BudgetOK cL c0 s54W_B:=fun β n tl tr h => by
 obtain ⟨b1,b2⟩:=s54_budget_B β n tl tr h
 have:=hL β n tl tr h
 exact ⟨by om,b2⟩
theorem s54_ms_search_B {cL c0:Nat} (hL:S54LazyTop' cL c0) (hJ:S54JoinStmt)
    (hb:∀ β n tl tr,htShape 3=.join β n tl tr -> cL*(tl.hardAt+tr.hardAt)+c0 ≤ 300000000):S54MsSpec2 :=
 s54_ms_search_of' hL (s54_batch_top_of_join hJ) (s54_budget_of hb)
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
theorem s54_ms_search_safe_of_join (hJ:S54JoinStmt):S54MsSpec2 :=
 s54_ms_search_B s54_lazy_top hJ s54_lazy_budget
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end
