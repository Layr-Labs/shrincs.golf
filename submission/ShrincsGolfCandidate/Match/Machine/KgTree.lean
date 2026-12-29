import ShrincsGolfCandidate.Match.Machine.KgArithmetic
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
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.FieldRun (joinAns_lt joinAns_limb small_lt)
open ShrincsGolfCandidate.S2769.Machine.TreeField (PrfAnswers prfHeader prfHeader_eq)
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
private theorem P_F_pos:0 < P_F:=by dc
private theorem P_F_lt_2_129:P_F < 2 ^ 129:=by dc
private theorem mem_bytes_val:MEMORY_BYTES=16777216:=rfl
private theorem mulhu_add_mul_eq (a x:Word) :
    (a*x).toNat+(rv64_mulhu a x).toNat*2 ^ 64=a.toNat*x.toNat:=by
 rw [BitVec.toNat_mul,rv64_mulhu_toNat];om
private theorem sltu_64 (x y:Word) :
    (if BitVec.ult x y=true then (1:Word) else 0).toNat =
     if x.toNat < y.toNat then 1 else 0 :=
 sltu_toNat x y
private theorem bv_add_carry (x y:Word) :
    (x+y).toNat+(if (x+y).toNat < y.toNat then 1 else 0)*2 ^ 64 =
     x.toNat+y.toNat:=by
 have hx:=x.isLt;have hy:=y.isLt
 rw [BVA];split <;> om
private theorem bv_add_carry_left (x y:Word) :
    (x+y).toNat+(if (x+y).toNat < x.toNat then 1 else 0)*2 ^ 64 =
     x.toNat+y.toNat:=by
 have hx:=x.isLt;have hy:=y.isLt
 rw [BVA];split <;> om
private theorem not_mem_sub {l1 l2:List Reg} (h:∀ r ∈ l1,r ∈ l2) {r:Reg} (hr:r ∉ l2) :
    r ∉ l1 :=
 fun hm => hr (h r hm)
private theorem bv_sub_borrow (x y:Word) :
    (x - y).toNat+y.toNat =
     x.toNat+(if x.toNat < y.toNat then 1 else 0)*2 ^ 64:=by
 have hx:=x.isLt;have hy:=y.isLt
 rw [BitVec.toNat_sub];split <;> om
private theorem mod64_7:(7#64:Word).toNat % 64=7:=rfl
private theorem mod64_21:(21#64:Word).toNat % 64=21:=rfl
private theorem mod64_22:(22#64:Word).toNat % 64=22:=rfl
private theorem mod64_42:(42#64:Word).toNat % 64=42:=rfl
private theorem mod64_43:(43#64:Word).toNat % 64=43:=rfl
private theorem mod64_57:(57#64:Word).toNat % 64=57:=rfl
private theorem mm_mid_recomb (t1 r:Word) (hr:r.toNat < 135) :
    (t1+((r - (t1 >>> 57)) <<< 57)).toNat=t1.toNat % 2 ^ 57+(r.toNat % 128)*2 ^ 57:=by
 have ht1:=t1.isLt
 have hsh:(t1 >>> 57).toNat=t1.toNat / 2 ^ 57:=by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 rw [BVA,BitVec.toNat_shiftLeft,BitVec.toNat_sub,hsh,Nat.shiftLeft_eq]
 have h1:t1.toNat=t1.toNat % 2 ^ 57+(t1.toNat / 2 ^ 57)*2 ^ 57:=(Nat.mod_add_div' ..).symm
 have h2:t1.toNat / 2 ^ 57 < 128:=by om
 have hpow:(2:Nat) ^ 64=128*2 ^ 57:=by norm_num
 have h3:(2 ^ 64 - t1.toNat / 2 ^ 57+r.toNat) % 2 ^ 64*2 ^ 57 % 2 ^ 64 =
     ((128+r.toNat - t1.toNat / 2 ^ 57) % 128)*2 ^ 57:=by
  rw [hpow,Nat.mul_mod_mul_right]
  have hdvd:128 ∣ 128*2 ^ 57:=⟨2 ^ 57,rfl⟩
  have ha:(128*2 ^ 57 - t1.toNat / 2 ^ 57+r.toNat) % (128*2 ^ 57) % 128 =
      (128+r.toNat - t1.toNat / 2 ^ 57) % 128:=by
   rw [Nat.mod_mod_of_dvd _ hdvd]
   om
  rw [ha]
 rw [h3];om
def s54Mm43Clob:List Reg:=[.x5,.x6,.x7,.x10,.x11,.x12,.x17,.x28,.x30]
shrincs_block s54Mm43A:=symRun {} (CODE_mulmod43.take 16) S54_PC_mulmod43 20
shrincs_block s54Mm43B:=symRun {} ((CODE_mulmod43.drop 16).take 18) (S54_PC_mulmod43+64#64) 24
shrincs_block s54Mm43C:=symRun {} ((CODE_mulmod43.drop 34).take 8) (S54_PC_mulmod43+136#64) 12
shrincs_block s54Mm43D:=symRun {} ((CODE_mulmod43.drop 42).take 4) (S54_PC_mulmod43+168#64) 8
private theorem s54_mm43A_val (a b c x d e f:Word)
    (hc:c.toNat ≤ 1) (hf:f.toNat ≤ 1) (hx:x.toNat ≤ 2 ^ 43) (s:MachineState)
    (h10:s.getReg .x10=a) (h11:s.getReg .x11=b) (h12:s.getReg .x12=c)
    (h13:s.getReg .x13=x) (h14:s.getReg .x14=d) (h15:s.getReg .x15=e) (h16:s.getReg .x16=f) :
    let u:=s54Mm43A.res.toState s
    let V:=(a.toNat+b.toNat*2 ^ 64+c.toNat*2 ^ 128)*x.toNat +
     (d.toNat+e.toNat*2 ^ 64+f.toNat*2 ^ 128)
    (u.getReg .x5).toNat+(u.getReg .x6).toNat*2 ^ 64+(u.getReg .x28).toNat*2 ^ 128=V /\
    (u.getReg .x28).toNat < 2 ^ 45:=by
 have ha:=a.isLt;have hb:=b.isLt;have hd:=d.isLt;have he:=e.isLt
 have hlo:=mulhu_add_mul_eq a x
 have hmi:=mulhu_add_mul_eq b x
 have hcx:c.toNat*x.toNat ≤ 2 ^ 43:=by
  calc c.toNat*x.toNat ≤ 1*2 ^ 43:=Nat.mul_le_mul hc hx
   _=2 ^ 43:=Nat.one_mul _
 have hhi:(c*x).toNat=c.toNat*x.toNat:=by
  rw [BitVec.toNat_mul,NML (by om)]
 have hq1:(rv64_mulhu a x).toNat ≤ 2 ^ 43:=by
  rw [rv64_mulhu_toNat]
  have hmul:a.toNat*x.toNat ≤ (2 ^ 64 - 1)*2 ^ 43:=Nat.mul_le_mul (by om) hx
  om
 have hq2:(rv64_mulhu b x).toNat ≤ 2 ^ 43:=by
  rw [rv64_mulhu_toNat]
  have hmul:b.toNat*x.toNat ≤ (2 ^ 64 - 1)*2 ^ 43:=Nat.mul_le_mul (by om) hx
  om
 simp only [Result.toState,SGR,s54Mm43A.res,RegFile.get,E.eval,BinOp.eval,
  h10,h11,h12,h13,h14,h15,h16]
 set c0W:Word:=if BitVec.ult (a*x+d) d=true then (1:Word) else 0
 have hc0:c0W.toNat=if (a*x+d).toNat < d.toNat then 1 else 0:=sltu_64 (a*x+d) d
 have hc0_le:c0W.toNat ≤ 1:=by rw [hc0];split <;> om
 have hc1:=sltu_64 (rv64_mulhu a x+c0W+b*x) (b*x)
 have hc2:=sltu_64 (rv64_mulhu a x+c0W+b*x+e) e
 have hax:=(a*x).isLt;have hbx:=(b*x).isLt
 have hr1:(rv64_mulhu a x+c0W).toNat=(rv64_mulhu a x).toNat+c0W.toNat:=by
  rw [BVA,NML (by om)]
 have h1:=bv_add_carry (a*x) d
 have h2:=bv_add_carry (rv64_mulhu a x+c0W) (b*x)
 have h3:=bv_add_carry (rv64_mulhu a x+c0W+b*x) e
 have hc1_le:(if (rv64_mulhu a x+c0W+b*x).toNat < (b*x).toNat then 1 else 0) ≤ 1:=by split <;> om
 have hc2_le:(if (rv64_mulhu a x+c0W+b*x+e).toNat < e.toNat then 1 else 0) ≤ 1:=by split <;> om
 have h4:(rv64_mulhu b x+c*x +
     (if BitVec.ult (rv64_mulhu a x+c0W+b*x) (b*x)=true then (1:Word) else 0) +
     (if BitVec.ult (rv64_mulhu a x+c0W+b*x+e) e=true then (1:Word) else 0)+f).toNat =
     (rv64_mulhu b x).toNat+c.toNat*x.toNat +
     (if (rv64_mulhu a x+c0W+b*x).toNat < (b*x).toNat then 1 else 0) +
     (if (rv64_mulhu a x+c0W+b*x+e).toNat < e.toNat then 1 else 0)+f.toNat:=by
  rw [BVA,BVA,BVA,BVA,hhi,hc1,hc2]
  repeat (rw [NML (by om)])
 rw [h4]
 constructor
 · have hdist:(a.toNat+b.toNat*2 ^ 64+c.toNat*2 ^ 128)*x.toNat =
       a.toNat*x.toNat+(b.toNat*x.toNat)*2 ^ 64+(c.toNat*x.toNat)*2 ^ 128:=by ring
   rw [hdist]
   linarith
 · om
private theorem or57_45 (u h:Word) (hu:u.toNat < 2 ^ 45) :
    (u <<< 7 ||| h >>> 57).toNat=u.toNat*2 ^ 7+h.toNat / 2 ^ 57:=by
 have hh:h.toNat / 2 ^ 57 < 2 ^ 7:=by have:=h.isLt;om
 have h1:=nat_lor_eq_add_of_shift (b:=u.toNat) hh
 rw [Nat.shiftLeft_eq] at h1
 rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
  NML (by om:u.toNat*2 ^ 7 < 2 ^ 64),Nat.or_comm,h1,Nat.add_comm]
private theorem s54_mm43B_val (x5 x6 x28:Word) (V:Nat)
    (hV_id:x5.toNat+x6.toNat*2 ^ 64+x28.toNat*2 ^ 128=V)
    (hhi_lt:x28.toNat < 2 ^ 45) (hq_le:V / 2 ^ 121 / 135 ≤ 2 ^ 43)
    (s:MachineState) (h5:s.getReg .x5=x5) (h6:s.getReg .x6=x6) (h28:s.getReg .x28=x28) :
    let v:=s54Mm43B.res.toState s
    let top:=V / 2 ^ 121
    let q:=top / 135
    let r:=top % 135
    let S:=V % 2 ^ 121+r*2 ^ 121+(2 ^ 21 - 1)*q
    v.getReg .x17=W64 q /\
    (v.getReg .x10).toNat+(v.getReg .x11).toNat*2 ^ 64+(v.getReg .x12).toNat*2 ^ 128=S /\
    (v.getReg .x12).toNat ≤ 1:=by
 set top:=V / 2 ^ 121
 set q:=top / 135
 set r:=top % 135
 set S:=V % 2 ^ 121+r*2 ^ 121+(2 ^ 21 - 1)*q
 have hx5:=x5.isLt;have hx6:=x6.isLt
 have htop_eq:((x28 <<< 7) ||| (x6 >>> 57)).toNat=top:=by
  dsimp only [top];rw [or57_45 x28 x6 hhi_lt,← hV_id];om
 have hr_lt:r < 135:=Nat.mod_lt _ (by dc)
 set remW:=rv64_remu ((x28 <<< 7) ||| (x6 >>> 57)) 135#64
 set qW:=rv64_divu ((x28 <<< 7) ||| (x6 >>> 57)) 135#64
 have hqW:qW.toNat=q:=by
  rw [rv64_divu_toNat _ _ (by dc),htop_eq];rfl
 have hrem_eq:remW.toNat=r:=by
  rw [rv64_remu_toNat _ _ (by dc),htop_eq];rfl
 have hcorr_q:((qW <<< 21) - qW).toNat=(2 ^ 21 - 1)*q:=by
  have h21_lt:(2 ^ 21 - 1)*q < 2 ^ 64:=by
   have h1:(2 ^ 21 - 1)*q ≤ (2 ^ 21 - 1)*2 ^ 43:=Nat.mul_le_mul_left _ hq_le
   om
  rw [BitVec.toNat_sub,BitVec.toNat_shiftLeft,hqW,Nat.shiftLeft_eq]
  by_cases hq_max:q < 2 ^ 43
  · have:q*2 ^ 21 < 2 ^ 64:=by om
    rw [NML this];om
  · have hq_val:q=2 ^ 43:=by om
    rw [hq_val];dc
 have hmid:=mm_mid_recomb x6 remW (by rw [hrem_eq];exact hr_lt)
 rw [hrem_eq] at hmid
 set corrW:=(qW <<< 21) - qW
 have hc0:=sltu_64 (x5+corrW) x5
 have ha0_sum:=bv_add_carry_left x5 corrW
 set midW:=x6+((remW - (x6 >>> 57)) <<< 57)
 set c0W:Word:=if BitVec.ult (x5+corrW) x5=true then (1:Word) else 0
 have hc0W_le:c0W.toNat ≤ 1:=by rw [hc0];split <;> om
 have hc1:=sltu_64 (midW+c0W) c0W
 have ha1_sum:=bv_add_carry midW c0W
 have hr7:(remW >>> 7).toNat=r / 128:=by
  rw [BitVec.toNat_ushiftRight,hrem_eq,Nat.shiftRight_eq_div_pow]
 have ha2_eq:((remW >>> 7)+(if BitVec.ult (midW+c0W) c0W=true then (1:Word) else 0)).toNat =
     r / 128+(if (midW+c0W).toNat < c0W.toNat then 1 else 0):=by
  rw [BVA,hr7,hc1,NML (by om)]
 have hVmod:V % 2 ^ 121=x5.toNat+x6.toNat % 2 ^ 57*2 ^ 64:=by
  rw [← hV_id];om
 simp only [Result.toState,SGR,s54Mm43B.res,RegFile.get,E.eval,BinOp.eval,
  h5,h6,h28,mod64_7,mod64_57,mod64_21]
 refine ⟨?_,?_,?_⟩
 · apply BVE
   rw [hqW,BVN (by om)]
 · change (x5+corrW).toNat+(midW+c0W).toNat*2 ^ 64 +
       ((remW >>> 7)+(if BitVec.ult (midW+c0W) c0W=true then (1:Word) else 0)).toNat*2 ^ 128=S
   rw [ha2_eq]
   dsimp only [S]
   have hha0:(x5+corrW).toNat+c0W.toNat*2 ^ 64=x5.toNat+(2 ^ 21 - 1)*q:=by
    rw [hc0,← hcorr_q];exact ha0_sum
   have hr_split:r=r % 128+r / 128*128:=(Nat.mod_add_div' r 128).symm
   have hmid':midW.toNat=x6.toNat % 2 ^ 57+r % 128*2 ^ 57:=hmid
   linarith
 · change ((remW >>> 7)+(if BitVec.ult (midW+c0W) c0W=true then (1:Word) else 0)).toNat ≤ 1
   rw [ha2_eq]
   have:r / 128 ≤ 1:=by om
   have h128:r / 128=1 -> (midW+c0W).toNat < c0W.toNat -> False:=by
    intro hr1 hlt
    have hrm:r % 128 < 7:=by om
    have hmid_lt:midW.toNat < 2 ^ 64 - 1:=by om
    rw [BVA,NML (by om)] at hlt
    om
   by_cases hlt:(midW+c0W).toNat < c0W.toNat
   · rw [if_pos hlt]
     have hr0:r / 128=0:=by by_contra hne;exact h128 (by om) hlt
     om
   · rw [if_neg hlt];om
private theorem s54_mm43C_val (v10 v11:Word) (v12_1:Nat) (S:Nat)
    (hS_eq:v10.toNat+v11.toNat*2 ^ 64+v12_1*2 ^ 128=S)
    (hv12:v12_1=1) (hS_bd:S < P_F+2 ^ 64)
    (s:MachineState) (h10:s.getReg .x10=v10) (h11:s.getReg .x11=v11) :
    let w:=s54Mm43C.res.toState s
    w.getReg .x5=v10+0x1fffff#64 /\
    (v10+0x1fffff#64).toNat+(if (v10+0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0)*2 ^ 64 =
     v10.toNat+(2 ^ 21 - 1) /\
    (w.getReg .x6=7#64 <-> P_F ≤ S):=by
 have hP:P_F=135*2 ^ 121 - 2 ^ 21+1:=rfl
 have hv10:=v10.isLt;have hv11:=v11.isLt
 have hc_corr:=sltu_64 (v10+0x1fffff#64) 0x1fffff#64
 have hw5_sum:(v10+0x1fffff#64).toNat+(if (v10+0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0)*2 ^ 64 =
     v10.toNat+(2 ^ 21 - 1):=by
  rw [BVA];simp only [BVO];split <;> om
 simp only [Result.toState,SGR,s54Mm43C.res,RegFile.get,E.eval,BinOp.eval,
  h10,h11,mod64_57]
 refine ⟨trivial,hw5_sum,?_⟩
 have hw6_toNat:((v11+if (v10+2097151#64).ult 2097151#64=true then (1:Word) else 0) >>> 57).toNat =
     (v11.toNat+(if (v10+0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0)) / 2 ^ 57:=by
  rw [BitVec.toNat_ushiftRight,BVA,hc_corr,
   show (0x1fffff#64:Word).toNat=2 ^ 21 - 1 from rfl,
   NML (by om),Nat.shiftRight_eq_div_pow]
 rw [← BitVec.toNat_inj,hw6_toNat,show (7#64:Word).toNat=7 from rfl]
 om
private theorem mm43_divmod_facts (acc x c:Nat) (hacc:acc < P_F) (hx:x ≤ 2 ^ 43) (hc:c < P_F) :
    let V:=acc*x+c
    let top:=V / 2 ^ 121
    let q:=top / 135
    let r:=top % 135
    let S:=V % 2 ^ 121+r*2 ^ 121+(2 ^ 21 - 1)*q
    q ≤ 2 ^ 43 /\ V=q*P_F+S /\ S < P_F+2 ^ 64:=by
 intro V top q r S
 have hmul:acc*x ≤ (P_F - 1)*2 ^ 43:=Nat.mul_le_mul (Nat.le_sub_one_of_lt hacc) hx
 have hV_bd:V ≤ (P_F - 1)*2 ^ 43+(P_F - 1):=Nat.add_le_add hmul (Nat.le_sub_one_of_lt hc)
 have hconst:(P_F - 1)*2 ^ 43+(P_F - 1) < (2 ^ 43+1)*(135*2 ^ 121):=by dc
 have hVlt:V < (2 ^ 43+1)*(135*2 ^ 121):=Nat.lt_of_le_of_lt hV_bd hconst
 have htop_lt:top < (2 ^ 43+1)*135 :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 121),Nat.mul_assoc];exact hVlt)
 have hq_lt:q < 2 ^ 43+1 :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact htop_lt)
 have hq_le:q ≤ 2 ^ 43:=Nat.le_of_lt_succ hq_lt
 have hV_S:V=q*P_F+S:=by
  have h1:V=top*2 ^ 121+V % 2 ^ 121:=(Nat.div_add_mod' V (2 ^ 121)).symm
  have h2:top=q*135+r:=(Nat.div_add_mod' top 135).symm
  have hP_add:P_F+(2 ^ 21 - 1)=135*2 ^ 121:=by dc
  have hqP:q*P_F+(2 ^ 21 - 1)*q=q*(135*2 ^ 121):=by
   rw [Nat.mul_comm (2 ^ 21 - 1) q,← Nat.left_distrib,hP_add]
  calc V=(q*135+r)*2 ^ 121+V % 2 ^ 121:=by rw [← h2,← h1]
   _=q*(135*2 ^ 121)+(V % 2 ^ 121+r*2 ^ 121):=by ring
   _=q*P_F+S:=by dsimp only [S];rw [← hqP];ring
 have hS_bd:S < P_F+2 ^ 64:=by
  have hmod:V % 2 ^ 121 < 2 ^ 121:=Nat.mod_lt V (by dc)
  have hr:r ≤ 134:=Nat.le_of_lt_succ (Nat.mod_lt top (by dc))
  have h1:V % 2 ^ 121+r*2 ^ 121 ≤ (2 ^ 121 - 1)+134*2 ^ 121 :=
   Nat.add_le_add (Nat.le_sub_one_of_lt hmod) (Nat.mul_le_mul_right _ hr)
  have h2:(2 ^ 21 - 1)*q ≤ (2 ^ 21 - 1)*2 ^ 43:=Nat.mul_le_mul_left _ hq_le
  have h3:(2 ^ 121 - 1)+134*2 ^ 121+(2 ^ 21 - 1)*2 ^ 43 < P_F+2 ^ 64:=by dc
  exact Nat.lt_of_le_of_lt (Nat.add_le_add h1 h2) h3
 exact ⟨hq_le,hV_S,hS_bd⟩
theorem s54_mulmod43_safe (s:MachineState) (hpc:s.pc=S54_PC_mulmod43)
    (acc x c:Nat) (hacc:acc < P_F) (hx:x ≤ 2 ^ 43) (hc:c < P_F)
    (hA:NatRegs s .x10 .x11 .x12 acc) (hxR:s.getReg .x13=W64 x)
    (hC:NatRegs s .x14 .x15 .x16 c) :
    ∃ t k cyc,k ≤ 47 /\ cyc ≤ 75 /\ SafeSteps s54KgImage s k cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     NatRegs t .x10 .x11 .x12 ((acc*x+c) % P_F) /\
     t.getReg .x17=W64 ((acc*x+c) / P_F) /\
     RegsPreserved s54Mm43Clob s t /\ (∀ a,t.getMem a=s.getMem a):=by
 have hP:P_F=135*2 ^ 121 - 2 ^ 21+1:=rfl
 have hacc_b:acc / 2 ^ 128 ≤ 1:=by om
 have hc_b:c / 2 ^ 128 ≤ 1:=by om
 have hA0:(s.getReg .x10).toNat=acc % 2 ^ 64:=by rw [hA.1,BVO]
 have hA1:(s.getReg .x11).toNat=acc / 2 ^ 64 % 2 ^ 64:=by rw [hA.2.1,BVO]
 have hA2:(s.getReg .x12).toNat=acc / 2 ^ 128:=by rw [hA.2.2,BVN (by om)]
 have hC0:(s.getReg .x14).toNat=c % 2 ^ 64:=by rw [hC.1,BVO]
 have hC1:(s.getReg .x15).toNat=c / 2 ^ 64 % 2 ^ 64:=by rw [hC.2.1,BVO]
 have hC2:(s.getReg .x16).toNat=c / 2 ^ 128:=by rw [hC.2.2,BVN (by om)]
 have hxN:(s.getReg .x13).toNat=x:=by rw [hxR,BVN (by om)]
 have hstA:=symRun_safe_sound s54Mm43A
  (by have h:=CodeAt.sub codeAt_mulmod43 0 16 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 have rA:RegsPreserved [.x5,.x6,.x7,.x28,.x30] s (s54Mm43A.res.toState s):=SymState.regsPreserved rfl s _
 have mA:∀ a,(s54Mm43A.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 have pu_pc:(s54Mm43A.res.toState s).pc=S54_PC_mulmod43+64#64:=rfl
 obtain ⟨hV_eq,hhi_lt⟩:=s54_mm43A_val (s.getReg .x10) (s.getReg .x11) (s.getReg .x12)
  (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)
  (by om) (by om) (by om) s rfl rfl rfl rfl rfl rfl rfl
 generalize s54Mm43A.res.toState s=u at hstA rA mA pu_pc hV_eq hhi_lt
 have hV_id:(u.getReg .x5).toNat+(u.getReg .x6).toNat*2 ^ 64+(u.getReg .x28).toNat*2 ^ 128=acc*x+c:=by
  have ha_sum:(s.getReg .x10).toNat+(s.getReg .x11).toNat*2 ^ 64+(s.getReg .x12).toNat*2 ^ 128=acc:=by
   rw [hA0,hA1,hA2];om
  have hc_sum:(s.getReg .x14).toNat+(s.getReg .x15).toNat*2 ^ 64+(s.getReg .x16).toNat*2 ^ 128=c:=by
   rw [hC0,hC1,hC2];om
  rw [hV_eq,ha_sum,hc_sum,hxN]
 set V:=acc*x+c with hV_def
 set top:=V / 2 ^ 121 with htop_def
 set q:=top / 135 with hq_def
 set r:=top % 135 with hr_def
 set S:=V % 2 ^ 121+r*2 ^ 121+(2 ^ 21 - 1)*q with hS_def
 obtain ⟨hq_le,hV_S,hS_bd⟩:q ≤ 2 ^ 43 /\ V=q*P_F+S /\ S < P_F+2 ^ 64 :=
  mm43_divmod_facts acc x c hacc hx hc
 have hstB:=symRun_safe_sound s54Mm43B (CodeAt.sub codeAt_mulmod43 16 18 (by decide +kernel)) u pu_pc trivial
 have rB:RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x17,.x28,.x30] u (s54Mm43B.res.toState u):=SymState.regsPreserved rfl u _
 have mB:∀ a,(s54Mm43B.res.toState u).getMem a=u.getMem a:=SymState.memEq_of_nil rfl u _
 have pv_pc:(s54Mm43B.res.toState u).pc =
     if (s54Mm43B.res.toState u).getReg .x12 == 0#64 then S54_PC_mulmod43+W64 (4*46)
     else S54_PC_mulmod43+136#64:=by
  simp only [Result.toState,SPC,SGR,s54Mm43B.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval]
  rfl
 obtain ⟨hq_eq,hS_eq,hS_hi⟩ :
     (s54Mm43B.res.toState u).getReg .x17=W64 q /\
     ((s54Mm43B.res.toState u).getReg .x10).toNat+((s54Mm43B.res.toState u).getReg .x11).toNat*2 ^ 64+((s54Mm43B.res.toState u).getReg .x12).toNat*2 ^ 128=S /\
     ((s54Mm43B.res.toState u).getReg .x12).toNat ≤ 1 :=
  s54_mm43B_val (u.getReg .x5) (u.getReg .x6) (u.getReg .x28) V
   hV_id hhi_lt hq_le u rfl rfl rfl
 generalize s54Mm43B.res.toState u=v at hstB rB mB pv_pc hq_eq hS_eq hS_hi
 clear hV_def htop_def hq_def hr_def hS_def hV_id hV_eq hhi_lt hA0 hA1 hA2 hC0 hC1 hC2 hxN hacc_b hc_b
 by_cases ha2_0:v.getReg .x12=0#64
 · have hS_lt_P:S < P_F:=by
    have h0:(v.getReg .x12).toNat=0:=by rw [ha2_0];rfl
    have:=(v.getReg .x10).isLt;have:=(v.getReg .x11).isLt;om
   have hdiv:V / P_F=q:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S,Nat.add_comm,Nat.mul_comm],hS_lt_P⟩).1
   have hmod:V % P_F=S:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S,Nat.add_comm,Nat.mul_comm],hS_lt_P⟩).2
   have pv:v.pc=S54_PC_mulmod43+W64 (4*46):=by
    rw [pv_pc,ha2_0];rfl
   have hret:=SafeSteps.of_ret codeAt_mulmod43 46 rfl v pv
   refine ⟨_,16+18+1,_,by om,?_,(hstA.trans hstB).trans hret,
    by change v.getReg .x1 &&& ~~~1#64=_;rw [rB .x1 (by dc),rA .x1 (by dc)],
    ?_,?_,fun r hr => (MGR ..).trans ((rB r hr).trans (rA r (not_mem_sub (by dc) hr))),
    fun a => (MGM ..).trans ((mB a).trans (mA a))⟩
   · have hcA:s54Mm43A.res.cycles ≤ 36:=by dc
     have hcB:s54Mm43B.res.cycles ≤ 38:=by dc
     om
   · rw [hmod]
     have:=(v.getReg .x10).isLt;have:=(v.getReg .x11).isLt
     have h0:(v.getReg .x12).toNat=0:=by rw [ha2_0];rfl
     refine ⟨BVE (by rw [MGR,BVO];om),
      BVE (by rw [MGR,BVO];om),
      BVE (by rw [MGR,h0,show S / 2 ^ 128=0 by om];rfl)⟩
   · rw [MGR,hq_eq,hdiv]
 · have ha2_1:(v.getReg .x12).toNat=1:=by
    have hne:(v.getReg .x12).toNat ≠ 0:=fun h => ha2_0 (BVE h)
    om
   have pv:v.pc=S54_PC_mulmod43+136#64:=by
    rw [pv_pc,if_neg (by simpa [beq_iff_eq] using ha2_0)]
   have hstC:=symRun_safe_sound s54Mm43C (CodeAt.sub codeAt_mulmod43 34 8 (by decide +kernel)) v pv trivial
   have rC:RegsPreserved [.x5,.x6,.x30] v (s54Mm43C.res.toState v):=SymState.regsPreserved rfl v _
   have mC:∀ a,(s54Mm43C.res.toState v).getMem a=v.getMem a:=SymState.memEq_of_nil rfl v _
   have pw_pc:(s54Mm43C.res.toState v).pc =
       if (s54Mm43C.res.toState v).getReg .x6 != 7#64 then S54_PC_mulmod43+W64 (4*46)
       else S54_PC_mulmod43+168#64:=by
    simp only [Result.toState,SPC,SGR,s54Mm43C.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval]
    rfl
   have hv10:=(v.getReg .x10).isLt;have hv11:=(v.getReg .x11).isLt
   obtain ⟨hw5,hw5_sum,hge_iff⟩ :
       (s54Mm43C.res.toState v).getReg .x5=v.getReg .x10+0x1fffff#64 /\
       (v.getReg .x10+0x1fffff#64).toNat+(if (v.getReg .x10+0x1fffff#64).toNat < 2 ^ 21 - 1 then 1 else 0)*2 ^ 64 =
        (v.getReg .x10).toNat+(2 ^ 21 - 1) /\
       ((s54Mm43C.res.toState v).getReg .x6=7#64 <-> P_F ≤ S) :=
    s54_mm43C_val (v.getReg .x10) (v.getReg .x11) (v.getReg .x12).toNat S
     hS_eq ha2_1 hS_bd v rfl rfl
   generalize s54Mm43C.res.toState v=w at hstC rC mC pw_pc hw5 hge_iff
   by_cases hge:P_F ≤ S
   · have hw6_7:w.getReg .x6=7#64:=hge_iff.mpr hge
     have pw:w.pc=S54_PC_mulmod43+168#64:=by
      rw [pw_pc,hw6_7];rfl
     have hstD:=symRun_safe_sound s54Mm43D (CodeAt.sub codeAt_mulmod43 42 4 (by decide +kernel)) w pw trivial
     have rD:RegsPreserved [.x10,.x11,.x12,.x17] w (s54Mm43D.res.toState w):=SymState.regsPreserved rfl w _
     have mD:∀ a,(s54Mm43D.res.toState w).getMem a=w.getMem a:=SymState.memEq_of_nil rfl w _
     have pz_pc:(s54Mm43D.res.toState w).pc=S54_PC_mulmod43+W64 (4*46):=rfl
     have hz10:(s54Mm43D.res.toState w).getReg .x10=w.getReg .x5:=rfl
     have hz11:(s54Mm43D.res.toState w).getReg .x11=0#64:=rfl
     have hz12:(s54Mm43D.res.toState w).getReg .x12=0#64:=rfl
     have hz17:(s54Mm43D.res.toState w).getReg .x17=w.getReg .x17+1#64:=rfl
     generalize s54Mm43D.res.toState w=z at hstD rD mD pz_pc hz10 hz11 hz12 hz17
     have hret:=SafeSteps.of_ret codeAt_mulmod43 46 rfl z pz_pc
     have hVS_sub:(q+1)*P_F+(S - P_F)=V:=by
      calc (q+1)*P_F+(S - P_F)=q*P_F+(P_F+(S - P_F)):=by ring
       _=q*P_F+S:=by rw [Nat.add_sub_of_le hge]
       _=V:=hV_S.symm
     have hdiv:V / P_F=q+1:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [← hVS_sub,Nat.add_comm,Nat.mul_comm],by omega⟩).1
     have hmod:V % P_F=S - P_F:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [← hVS_sub,Nat.add_comm,Nat.mul_comm],by omega⟩).2
     have hrem_eq_w5:(v.getReg .x10+0x1fffff#64).toNat=S - P_F:=by
      have hlt_w5:S - P_F < 2 ^ 64:=by om
      have hv11_ge:(v.getReg .x11).toNat ≥ 7*2 ^ 57 - 1:=by om
      have hcarry_if:(v.getReg .x10+0x1fffff#64).toNat < 2 ^ 21 - 1 ->
          (v.getReg .x11).toNat=7*2 ^ 57 - 1:=by intro _;om
      have hS_sub:S - P_F=(v.getReg .x10).toNat+(2 ^ 21 - 1)+((v.getReg .x11).toNat - (7*2 ^ 57 - 1))*2 ^ 64 - 2 ^ 64:=by
       om
      split at hw5_sum <;> om
     refine ⟨_,16+18+8+4+1,_,by om,?_,((((hstA.trans hstB).trans hstC).trans hstD).trans hret),
      by change z.getReg .x1 &&& ~~~1#64=_;rw [rD .x1 (by dc),rC .x1 (by dc),rB .x1 (by dc),rA .x1 (by dc)],
      ?_,?_,
      fun r hr => (MGR ..).trans <| (rD r (not_mem_sub (by dc) hr)).trans <|
       (rC r (not_mem_sub (by dc) hr)).trans <|
       (rB r hr).trans (rA r (not_mem_sub (by dc) hr)),
      fun a => (MGM ..).trans ((mD a).trans ((mC a).trans ((mB a).trans (mA a))))⟩
     · exact (by decide:s54Mm43A.res.cycles+s54Mm43B.res.cycles+s54Mm43C.res.cycles+s54Mm43D.res.cycles+1 ≤ 75)
     · rw [hmod]
       have hS_small:S - P_F < 2 ^ 64:=by om
       refine ⟨BVE (by rw [MGR,hz10,hw5,hrem_eq_w5,BVN hS_small]),
        BVE (by rw [MGR,hz11,BVO];simp only [BVO];om),
        BVE (by rw [MGR,hz12,BVO];simp only [BVO];om)⟩
     · rw [MGR,hz17,rC .x17 (by dc),hq_eq,hdiv]
       exact (BitVec.ofNat_add q 1).symm
   · have hw6_ne:w.getReg .x6 ≠ 7#64:=fun h => hge (hge_iff.mp h)
     have pw:w.pc=S54_PC_mulmod43+W64 (4*46):=by
      rw [pw_pc,if_pos (by simpa [bne_iff_ne] using hw6_ne)]
     have hret:=SafeSteps.of_ret codeAt_mulmod43 46 rfl w pw
     have hdiv:V / P_F=q:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S,Nat.add_comm,Nat.mul_comm],by omega⟩).1
     have hmod:V % P_F=S:=((Nat.div_mod_unique P_F_pos).mpr ⟨by rw [hV_S,Nat.add_comm,Nat.mul_comm],by omega⟩).2
     refine ⟨_,16+18+8+1,_,by om,?_,(((hstA.trans hstB).trans hstC).trans hret),
      by change w.getReg .x1 &&& ~~~1#64=_;rw [rC .x1 (by dc),rB .x1 (by dc),rA .x1 (by dc)],
      ?_,?_,
      fun r hr => (MGR ..).trans <| (rC r (not_mem_sub (by dc) hr)).trans <|
       (rB r hr).trans (rA r (not_mem_sub (by dc) hr)),
      fun a => (MGM ..).trans ((mC a).trans ((mB a).trans (mA a)))⟩
     · exact (by decide:s54Mm43A.res.cycles+s54Mm43B.res.cycles+s54Mm43C.res.cycles+1 ≤ 75)
     · rw [hmod]
       refine ⟨BVE (by rw [MGR,rC .x10 (by dc),BVO];om),
        BVE (by rw [MGR,rC .x11 (by dc),BVO];om),
        BVE (by rw [MGR,rC .x12 (by dc),ha2_1,show S / 2 ^ 128=1 by om];rfl)⟩
     · rw [MGR,rC .x17 (by dc),hq_eq,hdiv]
def s54Mm129Clob:List Reg :=
 [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x30]
private abbrev KMM129 (k:Nat):Word:=S54_PC_mulmod129+W64 (4*k)
shrincs_block s54Mm129A:=symRun {} (CODE_mulmod129.take 20) (KMM129 0) 24
shrincs_block s54Mm129B:=symRun {} ((CODE_mulmod129.drop 21).take 5) (KMM129 21) 8
shrincs_block s54Mm129C:=symRun {} ((CODE_mulmod129.drop 27).take 7) (KMM129 27) 10
shrincs_block s54Mm129D:=symRun {} ((CODE_mulmod129.drop 35).take 5) (KMM129 35) 8
shrincs_block s54Mm129E:=symRun {} ((CODE_mulmod129.drop 41).take 7) (KMM129 41) 10
shrincs_block s54Mm129F:=symRun {} ((CODE_mulmod129.drop 49).take 2) (KMM129 49) 4
private theorem limbs43_of_lt {b:Nat} (hb:b < 2 ^ 129) :
    let b0:=b % 2 ^ 43
    let b1:=b / 2 ^ 43 % 2 ^ 43
    let b2:=b / 2 ^ 86
    b0 < 2 ^ 43 /\ b1 < 2 ^ 43 /\ b2 < 2 ^ 43 /\ b=b0+2 ^ 43*(b1+2 ^ 43*b2):=by
 refine ⟨Nat.mod_lt _ (by dc),Nat.mod_lt _ (by dc),by om,by omega⟩
private theorem mm129_b0_eq (b0:Nat) (h0:b0 < 2 ^ 64) :
    ((W64 b0 <<< 21) >>> 21)=W64 (b0 % 2 ^ 43):=by
 apply BVE
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BVN h0,
  BVN (lt_trans (Nat.mod_lt _ (by dc)) (by dc)),
  Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
 have hpow:(2:Nat) ^ 64=2 ^ 43*2 ^ 21:=by norm_num
 rw [hpow,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by dc)]
private theorem mm129_b1_eq (b:Nat) (_hb:b < 2 ^ 129) :
    ((((W64 b >>> 43) ||| (W64 (b / 2 ^ 64) <<< 21)) <<< 21) >>> 21) =
     W64 (b / 2 ^ 43 % 2 ^ 43):=by
 have hb0:b % 2 ^ 64 / 2 ^ 43 < 2 ^ 21:=by om
 have hb1:b / 2 ^ 64 % 2 ^ 22 < 2 ^ 43:=by om
 have hor:((W64 b >>> 43) ||| (W64 (b / 2 ^ 64) <<< 21)).toNat =
     (b / 2 ^ 43) % 2 ^ 64:=by
  rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BVO,BVO,
   Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  have hpow:(2:Nat) ^ 64=2 ^ 43*2 ^ 21:=by norm_num
  have h1:=nat_lor_eq_add_of_shift (b:=(b / 2 ^ 64 % 2 ^ 64*2 ^ 21) % 2 ^ 64) (a:=b % 2 ^ 64 / 2 ^ 43) hb0
  rw [Nat.shiftLeft_eq] at h1
  have hmod:(b / 2 ^ 64 % 2 ^ 64*2 ^ 21) % 2 ^ 64=(b / 2 ^ 64 % 2 ^ 43)*2 ^ 21:=by
   have hpow:(2:Nat) ^ 64=2 ^ 43*2 ^ 21:=by norm_num
   om
  rw [hmod]
  have h1:=nat_lor_eq_add_of_shift (b:=b / 2 ^ 64 % 2 ^ 43) (a:=b % 2 ^ 64 / 2 ^ 43) hb0
  rw [Nat.shiftLeft_eq] at h1
  rw [h1]
  om
 apply BVE
 rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,hor,
  Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,
  BVN (lt_trans (Nat.mod_lt _ (by dc)) (by dc))]
 have hpow:(2:Nat) ^ 64=2 ^ 43*2 ^ 21:=by norm_num
 om
private theorem mm129_b2_eq (b:Nat) (hb:b < 2 ^ 129) :
    ((W64 (b / 2 ^ 64) >>> 22) ||| (W64 (b / 2 ^ 128) <<< 42)) =
     W64 (b / 2 ^ 86):=by
 have hb1:b / 2 ^ 64 % 2 ^ 64 / 2 ^ 22 < 2 ^ 42:=by om
 have hb2:b / 2 ^ 128 ≤ 1:=by om
 have h1:=nat_lor_eq_add_of_shift (b:=b / 2 ^ 128) (a:=b / 2 ^ 64 % 2 ^ 64 / 2 ^ 22) hb1
 rw [Nat.shiftLeft_eq] at h1
 apply BVE
 rw [BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BVO,
  BVN (by om),BVN (by om),
  Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
  NML (by om:b / 2 ^ 128*2 ^ 42 < 2 ^ 64),h1]
 om
theorem s54_mulmod129_safe (s:MachineState) (hpc:s.pc=S54_PC_mulmod129)
    (spVal a b:Nat) (hsp:s.getReg .x2=W64 spVal)
    (hsp8:spVal % 8=0) (hsplo:VM_HI+48 ≤ spVal) (hsphi:spVal ≤ MEMORY_BYTES)
    (ha:a < P_F) (hb:b < P_F)
    (hA:NatRegs s .x10 .x11 .x12 a) (hB:NatRegs s .x14 .x15 .x16 b) :
    ∃ t k cyc,k ≤ 290 /\ cyc ≤ 430 /\ SafeSteps s54KgImage s k cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     NatRegs t .x10 .x11 .x12 ((a*b) % P_F) /\
     RegsPreserved s54Mm129Clob s t /\
     MemEqOutside [(spVal - 48,spVal)] s t:=by
 have hmb:=mem_bytes_val
 have hb_lt:b < 2 ^ 129:=hb.trans P_F_lt_2_129
 obtain ⟨hb0_lt,hb1_lt,hb2_lt,hb_eq⟩:=limbs43_of_lt hb_lt
 set b0:=b % 2 ^ 43
 set b1:=b / 2 ^ 43 % 2 ^ 43
 set b2:=b / 2 ^ 86
 have hsp_lit:∀ (c:Word) (off:Nat),off ≤ 40 -> off % 8=0 ->
     c.toNat=2 ^ 64 - 48+off ->
     s.getReg .x2+c=W64 (spVal - 48+off):=by
  intro c off hoff _ hc
  rw [hsp];apply BVE
  rw [BVA,hc,BVN (by om),BVN (by om)]
  om
 have hsp_0:s.getReg .x2+18446744073709551568#64=W64 (spVal - 48+0) :=
  hsp_lit 18446744073709551568#64 0 (by dc) (by dc) (by dc)
 have hsp_8:s.getReg .x2+18446744073709551576#64=W64 (spVal - 48+8) :=
  hsp_lit 18446744073709551576#64 8 (by dc) (by dc) (by dc)
 have hsp_16:s.getReg .x2+18446744073709551584#64=W64 (spVal - 48+16) :=
  hsp_lit 18446744073709551584#64 16 (by dc) (by dc) (by dc)
 have hsp_24:s.getReg .x2+18446744073709551592#64=W64 (spVal - 48+24) :=
  hsp_lit 18446744073709551592#64 24 (by dc) (by dc) (by dc)
 have hsp_32:s.getReg .x2+18446744073709551600#64=W64 (spVal - 48+32) :=
  hsp_lit 18446744073709551600#64 32 (by dc) (by dc) (by dc)
 have hsp_40:s.getReg .x2+18446744073709551608#64=W64 (spVal - 48+40) :=
  hsp_lit 18446744073709551608#64 40 (by dc) (by dc) (by dc)
 have hsp_off_ok:∀ off:Nat,off ≤ 40 -> off % 8=0 ->
     safeAccessValid (W64 (spVal - 48+off)) 8=true:=by
  intro off hoff hoff8
  exact ok_hi (by om) (by om) (by om)
 have hsp_add_ok:∀ off:Nat,off ≤ 40 -> off % 8=0 ->
     safeAccessValid (W64 (spVal - 48)+W64 off) 8=true:=by
  intro off hoff hoff8
  rw [← BitVec.ofNat_add];exact hsp_off_ok off hoff hoff8
 have hA_run:=symRun_safe_sound s54Mm129A
  (by have h:=CodeAt.sub codeAt_mulmod129 0 20 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54Mm129A.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
    BVZ,hsp_0,hsp_8,hsp_16,hsp_24,hsp_32,hsp_40]
   exact ⟨hsp_off_ok 32 (by dc) (by dc),hsp_off_ok 24 (by dc) (by dc),
    hsp_off_ok 16 (by dc) (by dc),hsp_off_ok 8 (by dc) (by dc),
    hsp_off_ok 0 (by dc) (by dc),hsp_off_ok 40 (by dc) (by dc)⟩)
 set u1:=s54Mm129A.res.toState s with hu1
 have r1:RegsPreserved [.x2,.x5,.x6,.x13,.x14,.x15,.x16] s u1:=SymState.regsPreserved rfl s _
 have pu1:u1.pc=KMM129 20:=rfl
 have hsp1:u1.getReg .x2=W64 (spVal - 48):=by
  simp only [hu1,Result.toState,SGR,s54Mm129A.res,RegFile.get,E.eval,BinOp.eval]
  simpa only [Nat.add_zero] using hsp_0
 have m1_slot:∀ off:Nat,off ≤ 40 ->
     u1.getMem (W64 (spVal - 48+off)) =
      if off=32 then W64 b1
      else if off=24 then W64 b0
      else if off=16 then W64 (a / 2 ^ 128)
      else if off=8 then W64 (a / 2 ^ 64 % 2 ^ 64)
      else if off=0 then W64 a
      else if off=40 then s.getReg .x1
      else s.getMem (W64 (spVal - 48+off)):=by
  intro off hoff
  have ha1_eq:W64 (a / 2 ^ 64)=W64 (a / 2 ^ 64 % 2 ^ 64):=by
   apply BVE;simp
  have hslot_ne:∀ o1 o2:Nat,o1 ≤ 40 -> o2 ≤ 40 -> o1 ≠ o2 ->
      W64 (spVal - 48+o1) ≠ W64 (spVal - 48+o2):=by
   intro o1 o2 ho1 ho2 hne he
   have:=congrArg BitVec.toNat he
   rw [BVN (by om),BVN (by om)] at this;om
  simp only [hu1,Result.toState,SGM,s54Mm129A.res,memEval,Addr.eval,E.eval,BinOp.eval,
   BVZ,hsp_0,hsp_8,hsp_16,hsp_24,hsp_32,hsp_40]
  by_cases h32:off=32
  · subst h32;simp only [↓reduceIte,hB.1,hB.2.1,mod64_43,mod64_21]
    exact mm129_b1_eq b hb_lt
  · rw [if_neg (hslot_ne off 32 hoff (by dc) h32),if_neg h32]
    by_cases h24:off=24
    · subst h24
      have hb_mod64:W64 b=W64 (b % 2 ^ 64) :=
       BVE (by simp)
      rw [if_pos rfl,if_pos rfl,hB.1,mod64_21,hb_mod64,mm129_b0_eq (b % 2 ^ 64) (Nat.mod_lt _ (by dc))]
      exact congrArg (W64) (Nat.mod_mod_of_dvd b (Nat.pow_dvd_pow 2 (by dc)))
    · rw [if_neg (hslot_ne off 24 hoff (by dc) h24),if_neg h24]
      by_cases h16:off=16
      · subst h16;rw [if_pos rfl,if_pos rfl,hA.2.2]
      · rw [if_neg (hslot_ne off 16 hoff (by dc) h16),if_neg h16]
        by_cases h8:off=8
        · subst h8;rw [if_pos rfl,if_pos rfl,hA.2.1,ha1_eq]
        · rw [if_neg (hslot_ne off 8 hoff (by dc) h8),if_neg h8]
          by_cases h0:off=0
          · subst h0;rw [if_pos rfl,if_pos rfl,hA.1]
          · rw [if_neg (hslot_ne off 0 hoff (by dc) h0),if_neg h0]
            by_cases h40:off=40
            · subst h40;rw [if_pos rfl,if_pos rfl]
            · rw [if_neg (hslot_ne off 40 hoff (by dc) h40),if_neg h40]
 have hm1_out:MemEqOutside [(spVal - 48,spVal)] s u1:=by
  intro addr ha
  have h0:=ha (spVal - 48,spVal) (by simp);dsimp only at h0
  have hne_sp:∀ off:Nat,off ≤ 40 -> addr ≠ W64 (spVal - 48+off):=by
   intro off hoff heq
   rw [heq,BVN (by om)] at h0;om
  rw [hu1,Result.toState,SGM,memEval_eq_of_ne]
  intro kv hkv
  simp only [s54Mm129A.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
   simp only [Addr.eval,E.eval,BinOp.eval,BVZ,hsp_0,hsp_8,hsp_16,hsp_24,hsp_32,hsp_40]
  · exact hne_sp 32 (by dc)
  · exact hne_sp 24 (by dc)
  · exact hne_sp 16 (by dc)
  · exact hne_sp 8 (by dc)
  · exact hne_sp 0 (by dc)
  · exact hne_sp 40 (by dc)
 have u1_b2:u1.getReg .x13=W64 b2:=by
  simp only [hu1,Result.toState,SGR,s54Mm129A.res,RegFile.get,E.eval,BinOp.eval]
  rw [hB.2.1,hB.2.2,mod64_22,mod64_42]
  exact mm129_b2_eq b hb_lt
 obtain ⟨c1,st_c1,pc1,ra1,ra1_a,rc1,mc1⟩ :=
  s54_call_safe (tgt:=S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 20 1 (by decide +kernel)) rfl (by dc) u1 pu1
 obtain ⟨u2,k1,cy1,hk1,hcy1,st_m1,pu2,hA2,_,rm1,mm1⟩ :=
  s54_mulmod43_safe c1 pc1 a b2 0 ha (by om) P_F_pos
   ⟨(rc1 .x10 (by dc)).trans ((r1 .x10 (by dc)).trans hA.1),
    (rc1 .x11 (by dc)).trans ((r1 .x11 (by dc)).trans hA.2.1),
    (rc1 .x12 (by dc)).trans ((r1 .x12 (by dc)).trans hA.2.2)⟩
   ((rc1 .x13 (by dc)).trans u1_b2)
   ⟨(rc1 .x14 (by dc)).trans rfl,(rc1 .x15 (by dc)).trans rfl,(rc1 .x16 (by dc)).trans rfl⟩
 rw [Nat.add_zero] at hA2
 have pu2':u2.pc=KMM129 21:=by rw [pu2,ra1_a];dc
 have hB_run:=symRun_safe_sound s54Mm129B (CodeAt.sub codeAt_mulmod129 21 5 (by decide +kernel)) u2 pu2' trivial
 set u3:=s54Mm129B.res.toState u2 with hu3
 have rB:RegsPreserved [.x13,.x14,.x15,.x16] u2 u3:=SymState.regsPreserved rfl u2 _
 have mB:∀ addr,u3.getMem addr=u2.getMem addr:=SymState.memEq_of_nil rfl u2 _
 obtain ⟨c2,st_c2,pc2,ra2,ra2_a,rc2,mc2⟩ :=
  s54_call_safe (tgt:=S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 26 1 (by decide +kernel)) rfl (by dc) u3 rfl
 obtain ⟨u4,k2,cy2,hk2,hcy2,st_m2,pu4,hA4,_,rm2,mm2⟩ :=
  s54_mulmod43_safe c2 pc2 ((a*b2) % P_F) (2 ^ 43) 0 (Nat.mod_lt _ P_F_pos) le_rfl P_F_pos
   ⟨(rc2 .x10 (by dc)).trans ((rB .x10 (by dc)).trans hA2.1),
    (rc2 .x11 (by dc)).trans ((rB .x11 (by dc)).trans hA2.2.1),
    (rc2 .x12 (by dc)).trans ((rB .x12 (by dc)).trans hA2.2.2)⟩
   (by rw [rc2 .x13 (by dc)];rfl)
   ⟨(rc2 .x14 (by dc)).trans rfl,(rc2 .x15 (by dc)).trans rfl,(rc2 .x16 (by dc)).trans rfl⟩
 rw [Nat.add_zero] at hA4
 have pu4':u4.pc=KMM129 27:=by rw [pu4,ra2_a];dc
 have hsp_mem:∀ o,u4.getMem (W64 (spVal - 48+o))=u1.getMem (W64 (spVal - 48+o)):=by
  intro o;rw [mm2,mc2,mB,mm1,mc1]
 have u4_sp:u4.getReg .x2=W64 (spVal - 48) :=
  (rm2 .x2 (by dc)).trans <| (rc2 .x2 (by dc)).trans <| (rB .x2 (by dc)).trans <|
   (rm1 .x2 (by dc)).trans <| (rc1 .x2 (by dc)).trans hsp1
 have hC_run:=symRun_safe_sound s54Mm129C (CodeAt.sub codeAt_mulmod129 27 7 (by decide +kernel)) u4 pu4' (by
  simp only [Result.obligsSafe,s54Mm129C.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   u4_sp,BVZ]
  exact ⟨hsp_add_ok 32 (by dc) (by dc),hsp_add_ok 16 (by dc) (by dc),
   hsp_add_ok 8 (by dc) (by dc),by simpa only [Nat.add_zero] using hsp_off_ok 0 (by dc) (by dc)⟩)
 set u5:=s54Mm129C.res.toState u4 with hu5
 have rC:RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16] u4 u5:=SymState.regsPreserved rfl u4 _
 have mC:∀ addr,u5.getMem addr=u4.getMem addr:=SymState.memEq_of_nil rfl u4 _
 have ha_mod:W64 (a / 2 ^ 64 % 2 ^ 64)=W64 (a / 2 ^ 64):=by
  apply BVE;simp
 have u5_A:NatRegs u5 .x10 .x11 .x12 a:=by
  refine ⟨?_,?_,?_⟩ <;> simp only [hu5,Result.toState,SGR,s54Mm129C.res,RegFile.get,E.eval,BinOp.eval]
  · rw [u4_sp,show W64 (spVal - 48)=W64 (spVal - 48+0) from rfl,hsp_mem 0,m1_slot 0 (by dc)];rfl
  · rw [u4_sp,← BitVec.ofNat_add,hsp_mem 8,m1_slot 8 (by dc)]
    change W64 (a / 2 ^ 64 % 2 ^ 64)=_;exact ha_mod
  · rw [u4_sp,← BitVec.ofNat_add,hsp_mem 16,m1_slot 16 (by dc)];rfl
 have u5_13:u5.getReg .x13=W64 b1:=by
  simp only [hu5,Result.toState,SGR,s54Mm129C.res,RegFile.get,E.eval,BinOp.eval]
  rw [u4_sp,← BitVec.ofNat_add,hsp_mem 32,m1_slot 32 (by dc)];rfl
 have u5_C:NatRegs u5 .x14 .x15 .x16 (((a*b2) % P_F*2 ^ 43) % P_F):=by
  simp only [NatRegs,hu5,Result.toState,SGR,s54Mm129C.res,RegFile.get,E.eval]
  exact ⟨hA4.1,hA4.2.1,hA4.2.2⟩
 obtain ⟨c3,st_c3,pc3,ra3,ra3_a,rc3,mc3⟩ :=
  s54_call_safe (tgt:=S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 34 1 (by decide +kernel)) rfl (by dc) u5 rfl
 obtain ⟨u6,k3,cy3,hk3,hcy3,st_m3,pu6,hA6,_,rm3,mm3⟩ :=
  s54_mulmod43_safe c3 pc3 a b1 (((a*b2) % P_F*2 ^ 43) % P_F) ha (by om) (Nat.mod_lt _ P_F_pos)
   ⟨(rc3 .x10 (by dc)).trans u5_A.1,(rc3 .x11 (by dc)).trans u5_A.2.1,(rc3 .x12 (by dc)).trans u5_A.2.2⟩
   ((rc3 .x13 (by dc)).trans u5_13)
   ⟨(rc3 .x14 (by dc)).trans u5_C.1,(rc3 .x15 (by dc)).trans u5_C.2.1,(rc3 .x16 (by dc)).trans u5_C.2.2⟩
 have pu6':u6.pc=KMM129 35:=by rw [pu6,ra3_a];dc
 have hD_run:=symRun_safe_sound s54Mm129D (CodeAt.sub codeAt_mulmod129 35 5 (by decide +kernel)) u6 pu6' trivial
 set u7:=s54Mm129D.res.toState u6 with hu7
 have rD:RegsPreserved [.x13,.x14,.x15,.x16] u6 u7:=SymState.regsPreserved rfl u6 _
 have mD:∀ addr,u7.getMem addr=u6.getMem addr:=SymState.memEq_of_nil rfl u6 _
 obtain ⟨c4,st_c4,pc4,ra4,ra4_a,rc4,mc4⟩ :=
  s54_call_safe (tgt:=S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 40 1 (by decide +kernel)) rfl (by dc) u7 rfl
 obtain ⟨u8,k4,cy4,hk4,hcy4,st_m4,pu8,hA8,_,rm4,mm4⟩ :=
  s54_mulmod43_safe c4 pc4 _ (2 ^ 43) 0 (Nat.mod_lt _ P_F_pos) le_rfl P_F_pos
   ⟨(rc4 .x10 (by dc)).trans ((rD .x10 (by dc)).trans hA6.1),
    (rc4 .x11 (by dc)).trans ((rD .x11 (by dc)).trans hA6.2.1),
    (rc4 .x12 (by dc)).trans ((rD .x12 (by dc)).trans hA6.2.2)⟩
   (by rw [rc4 .x13 (by dc)];rfl)
   ⟨(rc4 .x14 (by dc)).trans rfl,(rc4 .x15 (by dc)).trans rfl,(rc4 .x16 (by dc)).trans rfl⟩
 rw [Nat.add_zero] at hA8
 have pu8':u8.pc=KMM129 41:=by rw [pu8,ra4_a];dc
 have hsp_mem2:∀ o,u8.getMem (W64 (spVal - 48+o))=u1.getMem (W64 (spVal - 48+o)):=by
  intro o;rw [mm4,mc4,mD,mm3,mc3,mC,hsp_mem]
 have u8_sp:u8.getReg .x2=W64 (spVal - 48) :=
  (rm4 .x2 (by dc)).trans <| (rc4 .x2 (by dc)).trans <| (rD .x2 (by dc)).trans <|
   (rm3 .x2 (by dc)).trans <| (rc3 .x2 (by dc)).trans <| (rC .x2 (by dc)).trans u4_sp
 have hE_run:=symRun_safe_sound s54Mm129E (CodeAt.sub codeAt_mulmod129 41 7 (by decide +kernel)) u8 pu8' (by
  simp only [Result.obligsSafe,s54Mm129E.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   u8_sp,BVZ]
  exact ⟨hsp_add_ok 24 (by dc) (by dc),hsp_add_ok 16 (by dc) (by dc),
   hsp_add_ok 8 (by dc) (by dc),by simpa only [Nat.add_zero] using hsp_off_ok 0 (by dc) (by dc)⟩)
 set u9:=s54Mm129E.res.toState u8 with hu9
 have rE:RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16] u8 u9:=SymState.regsPreserved rfl u8 _
 have mE:∀ addr,u9.getMem addr=u8.getMem addr:=SymState.memEq_of_nil rfl u8 _
 have u9_A:NatRegs u9 .x10 .x11 .x12 a:=by
  refine ⟨?_,?_,?_⟩ <;> simp only [hu9,Result.toState,SGR,s54Mm129E.res,RegFile.get,E.eval,BinOp.eval]
  · rw [u8_sp,show W64 (spVal - 48)=W64 (spVal - 48+0) from rfl,hsp_mem2 0,m1_slot 0 (by dc)];rfl
  · rw [u8_sp,← BitVec.ofNat_add,hsp_mem2 8,m1_slot 8 (by dc)]
    change W64 (a / 2 ^ 64 % 2 ^ 64)=_;exact ha_mod
  · rw [u8_sp,← BitVec.ofNat_add,hsp_mem2 16,m1_slot 16 (by dc)];rfl
 have u9_13:u9.getReg .x13=W64 b0:=by
  simp only [hu9,Result.toState,SGR,s54Mm129E.res,RegFile.get,E.eval,BinOp.eval]
  rw [u8_sp,← BitVec.ofNat_add,hsp_mem2 24,m1_slot 24 (by dc)];rfl
 have u9_C:NatRegs u9 .x14 .x15 .x16 (((a*b1+a*b2 % P_F*2 ^ 43 % P_F) % P_F*2 ^ 43) % P_F):=by
  simp only [NatRegs,hu9,Result.toState,SGR,s54Mm129E.res,RegFile.get,E.eval]
  exact ⟨hA8.1,hA8.2.1,hA8.2.2⟩
 obtain ⟨c5,st_c5,pc5,ra5,ra5_a,rc5,mc5⟩ :=
  s54_call_safe (tgt:=S54_PC_mulmod43) (CodeAt.sub codeAt_mulmod129 48 1 (by decide +kernel)) rfl (by dc) u9 rfl
 obtain ⟨u10,k5,cy5,hk5,hcy5,st_m5,pu10,hA10,_,rm5,mm5⟩ :=
  s54_mulmod43_safe c5 pc5 a b0 _ ha (by om) (Nat.mod_lt _ P_F_pos)
   ⟨(rc5 .x10 (by dc)).trans u9_A.1,(rc5 .x11 (by dc)).trans u9_A.2.1,(rc5 .x12 (by dc)).trans u9_A.2.2⟩
   ((rc5 .x13 (by dc)).trans u9_13)
   ⟨(rc5 .x14 (by dc)).trans u9_C.1,(rc5 .x15 (by dc)).trans u9_C.2.1,(rc5 .x16 (by dc)).trans u9_C.2.2⟩
 have pu10':u10.pc=KMM129 49:=by rw [pu10,ra5_a];dc
 have u10_sp:u10.getReg .x2=W64 (spVal - 48) :=
  (rm5 .x2 (by dc)).trans <| (rc5 .x2 (by dc)).trans <| (rE .x2 (by dc)).trans u8_sp
 have hF_run:=symRun_safe_sound s54Mm129F (CodeAt.sub codeAt_mulmod129 49 2 (by decide +kernel)) u10 pu10' (by
  simp only [Result.obligsSafe,s54Mm129F.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,u10_sp]
  exact hsp_add_ok 40 (by dc) (by dc))
 set u11:=s54Mm129F.res.toState u10 with hu11
 have rF:RegsPreserved [.x1,.x2] u10 u11:=SymState.regsPreserved rfl u10 _
 have mF:∀ addr,u11.getMem addr=u10.getMem addr:=SymState.memEq_of_nil rfl u10 _
 have hret:=SafeSteps.of_ret codeAt_mulmod129 51 rfl u11 rfl
 have u11_ra:u11.getReg .x1=s.getReg .x1:=by
  simp only [hu11,Result.toState,SGR,s54Mm129F.res,RegFile.get,E.eval,BinOp.eval]
  rw [u10_sp,← BitVec.ofNat_add,mm5,mc5,mE,hsp_mem2 40,m1_slot 40 (by dc)];rfl
 have u11_sp:u11.getReg .x2=W64 spVal:=by
  simp only [hu11,Result.toState,SGR,s54Mm129F.res,RegFile.get,E.eval,BinOp.eval,u10_sp]
  apply BVE;rw [BVA,BVN (by om),
   BVN (by om)];simp only [BVO];om
 have hmath:(a*b0+((a*b1+(a*b2) % P_F*2 ^ 43 % P_F) % P_F*2 ^ 43) % P_F) % P_F=(a*b) % P_F:=by
  change (a*b0+((a*b1+(a*b2) % P_F*2 ^ 43 % P_F) % P_F*2 ^ 43) % P_F) ≡ a*b [MOD P_F]
  have h1:(a*b2) % P_F*2 ^ 43 % P_F ≡ a*b2*2 ^ 43 [MOD P_F] :=
   (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
  have h2:(a*b1+(a*b2) % P_F*2 ^ 43 % P_F) % P_F*2 ^ 43 % P_F ≡
      (a*b1+a*b2*2 ^ 43)*2 ^ 43 [MOD P_F] :=
   (Nat.mod_modEq _ _).trans (((Nat.mod_modEq _ _).trans (h1.add_left _)).mul_right _)
  have h3:a*b0+(a*b1+a*b2*2 ^ 43)*2 ^ 43=a*b:=by rw [hb_eq];ring
  rw [← h3]
  exact h2.add_left _
 have hsteps:=(((((((((((((hA_run.trans st_c1).trans st_m1).trans hB_run).trans st_c2).trans st_m2).trans
  hC_run).trans st_c3).trans st_m3).trans hD_run).trans st_c4).trans st_m4).trans hE_run).trans st_c5).trans st_m5 |>.trans hF_run |>.trans hret
 have hs_blk:s54Mm129A.res.steps+s54Mm129B.res.steps+s54Mm129C.res.steps +
     s54Mm129D.res.steps+s54Mm129E.res.steps+s54Mm129F.res.steps+6 ≤ 55:=by dc
 have hc_blk:s54Mm129A.res.cycles+s54Mm129B.res.cycles+s54Mm129C.res.cycles +
     s54Mm129D.res.cycles+s54Mm129E.res.cycles+s54Mm129F.res.cycles+6 ≤ 55:=by dc
 refine ⟨_,_,_,by om,by om,hsteps,
  by change u11.getReg .x1 &&& ~~~1#64=_;rw [u11_ra],
  ?_,?_,?_⟩
 · rw [← hmath]
   exact ⟨(MGR ..).trans ((rF .x10 (by dc)).trans hA10.1),
    (MGR ..).trans ((rF .x11 (by dc)).trans hA10.2.1),
    (MGR ..).trans ((rF .x12 (by dc)).trans hA10.2.2)⟩
 · intro r hr
   by_cases hr1:r=.x1
   · subst hr1;exact (MGR ..).trans u11_ra
   · by_cases hr2:r=.x2
     · subst hr2;exact (MGR ..).trans (u11_sp.trans hsp.symm)
     · exact (MGR ..).trans <| (rF r (by simp [hr1,hr2])).trans <|
        (rm5 r (not_mem_sub (by dc) hr)).trans <|
        (rc5 r (by simp [hr1])).trans <|
        (rE r (not_mem_sub (by dc) hr)).trans <|
        (rm4 r (not_mem_sub (by dc) hr)).trans <|
        (rc4 r (by simp [hr1])).trans <|
        (rD r (not_mem_sub (by dc) hr)).trans <|
        (rm3 r (not_mem_sub (by dc) hr)).trans <|
        (rc3 r (by simp [hr1])).trans <|
        (rC r (not_mem_sub (by dc) hr)).trans <|
        (rm2 r (not_mem_sub (by dc) hr)).trans <|
        (rc2 r (by simp [hr1])).trans <|
        (rB r (not_mem_sub (by dc) hr)).trans <|
        (rm1 r (not_mem_sub (by dc) hr)).trans <|
        (rc1 r (by simp [hr1])).trans <|
        r1 r (by intro hm;rcases (by simpa using hm:r=.x2 \/ r ∈ [.x5,.x6,.x13,.x14,.x15,.x16]) with rfl | hm';exact hr2 rfl;exact not_mem_sub (by dc) hr hm')
 · intro addr ha
   rw [MGM,mF,mm5,mc5,mE,mm4,mc4,mD,mm3,mc3,mC,mm2,mc2,mB,mm1,mc1,hm1_out addr ha]
def s54AmClob:List Reg:=[.x5,.x6,.x7,.x10,.x11,.x12,.x14,.x15,.x28,.x30]
shrincs_block s54AmA:=symRun {} (CODE_addmod129.take 24) S54_PC_addmod129 28
shrincs_block s54AmB:=symRun {} ((CODE_addmod129.drop 24).take 3) (S54_PC_addmod129+96#64) 6
private theorem sub_2limbs_id (x0 x1 y0 y1:Word) :
    let c0:Word:=if BitVec.ult x0 y0=true then (1:Word) else 0
    let b1:=if x1.toNat < y1.toNat then 1 else 0
    let b2:=if (x1 - y1).toNat < c0.toNat then 1 else 0
    (x0 - y0).toNat+(x1 - y1 - c0).toNat*2 ^ 64+(y0.toNat+y1.toNat*2 ^ 64) =
     x0.toNat+x1.toNat*2 ^ 64+(b1+b2)*2 ^ 128 /\
    ((if BitVec.ult x1 y1=true then (1:Word) else 0) |||
     (if BitVec.ult (x1 - y1) c0=true then (1:Word) else 0)).toNat=b1+b2 /\
    b1+b2 ≤ 1:=by
 have hc0:=sltu_64 x0 y0
 have hc1:=sltu_64 x1 y1
 have hc2:=sltu_64 (x1 - y1) (if BitVec.ult x0 y0=true then (1:Word) else 0)
 have hs0:=bv_sub_borrow x0 y0
 have hs1:=bv_sub_borrow x1 y1
 have hs2:=bv_sub_borrow (x1 - y1) (if BitVec.ult x0 y0=true then (1:Word) else 0)
 have hx1:=x1.isLt;have hy1:=y1.isLt
 have hnb:¬ (x1.toNat < y1.toNat /\ (x1 - y1).toNat < (if BitVec.ult x0 y0=true then (1:Word) else 0).toNat):=by
  rintro ⟨h1,h2⟩
  have:(x1 - y1).toNat=2 ^ 64+x1.toNat - y1.toNat:=by rw [BitVec.toNat_sub];om
  rw [hc0] at h2;split at h2 <;> om
 have hor:((if BitVec.ult x1 y1=true then (1:Word) else 0) |||
     (if BitVec.ult (x1 - y1) (if BitVec.ult x0 y0=true then (1:Word) else 0)=true then (1:Word) else 0)).toNat =
     (if x1.toNat < y1.toNat then 1 else 0) +
     (if (x1 - y1).toNat < (if BitVec.ult x0 y0=true then (1:Word) else 0).toNat then 1 else 0):=by
  rw [BitVec.toNat_or,hc1,hc2]
  by_cases h1:x1.toNat < y1.toNat <;> by_cases h2:(x1 - y1).toNat < (if BitVec.ult x0 y0=true then (1:Word) else 0).toNat
  · exact absurd ⟨h1,h2⟩ hnb
  · rw [if_pos h1,if_neg h2];dc
  · rw [if_neg h1,if_pos h2];dc
  · rw [if_neg h1,if_neg h2];dc
 refine ⟨?_,hor,?_⟩
 · linarith
 · by_cases h1:x1.toNat < y1.toNat <;>
    by_cases h2:(x1 - y1).toNat < (if BitVec.ult x0 y0=true then (1:Word) else 0).toNat
   · exact absurd ⟨h1,h2⟩ hnb
   · rw [if_pos h1,if_neg h2]
   · rw [if_neg h1,if_pos h2]
   · rw [if_neg h1,if_neg h2];dc
private theorem s54_amA_val (a0W a1W a2W b0W b1W b2W:Word) (a b:Nat)
    (ha:a < P_F) (hb:b < P_F)
    (hsum_a:a0W.toNat+a1W.toNat*2 ^ 64+a2W.toNat*2 ^ 128=a)
    (hsum_b:b0W.toNat+b1W.toNat*2 ^ 64+b2W.toNat*2 ^ 128=b)
    (_ha2L:a2W.toNat ≤ 1) (_hb2L:b2W.toNat ≤ 1)
    (s:MachineState)
    (h10:s.getReg .x10=a0W) (h11:s.getReg .x11=a1W) (h12:s.getReg .x12=a2W)
    (h14:s.getReg .x14=b0W) (h15:s.getReg .x15=b1W) (h16:s.getReg .x16=b2W) :
    let u:=s54AmA.res.toState s
    (u.getReg .x10).toNat+(u.getReg .x11).toNat*2 ^ 64+(u.getReg .x12).toNat*2 ^ 128=a+b /\
    (u.getReg .x12).toNat ≤ 2 /\
    (P_F ≤ a+b -> (u.getReg .x28).toNat+(u.getReg .x30).toNat*2 ^ 64 +
     ((u.getReg .x12).toNat - (u.getReg .x14).toNat)*2 ^ 128=a+b - P_F) /\
    (u.getReg .x14).toNat ≤ 2 /\
    ((u.getReg .x12).toNat < (u.getReg .x14).toNat <-> a+b < P_F):=by
 have hP:P_F=135*2 ^ 121 - 2 ^ 21+1:=rfl
 set s0:=a0W+b0W
 set c0W:Word:=if BitVec.ult s0 b0W=true then (1:Word) else 0
 set s1:=a1W+b1W+c0W
 set c1W:Word:=if BitVec.ult (a1W+b1W) b1W=true then (1:Word) else 0
 set c2W:Word:=if BitVec.ult s1 c0W=true then (1:Word) else 0
 set s2:=a2W+b2W+(c1W+c2W)
 have hc0:=sltu_64 s0 b0W
 have hc1:=sltu_64 (a1W+b1W) b1W
 have hc2:=sltu_64 s1 c0W
 have hc0L:c0W.toNat ≤ 1:=by rw [hc0];split <;> om
 have hc1L:c1W.toNat ≤ 1:=by rw [hc1];split <;> om
 have hc2L:c2W.toNat ≤ 1:=by rw [hc2];split <;> om
 have h1:=bv_add_carry a0W b0W
 have h2a:=bv_add_carry a1W b1W
 have h2b:=bv_add_carry (a1W+b1W) c0W
 have hs2_eq:s2.toNat=a2W.toNat+b2W.toNat+c1W.toNat+c2W.toNat:=by
  have h12:(a2W+b2W).toNat=a2W.toNat+b2W.toNat:=by
   rw [BVA,NML (by om)]
  have hc12:(c1W+c2W).toNat=c1W.toNat+c2W.toNat:=by
   rw [BVA,NML (by om)]
  dsimp only [s2]
  rw [BVA,h12,hc12,NML (by om)];om
 have hsum:s0.toNat+s1.toNat*2 ^ 64+s2.toNat*2 ^ 128=a+b:=by
  have h1':s0.toNat+c0W.toNat*2 ^ 64=a0W.toNat+b0W.toNat:=by rw [hc0];exact h1
  have h2b':s1.toNat+c2W.toNat*2 ^ 64=(a1W+b1W).toNat+c0W.toNat:=by rw [hc2];exact h2b
  have h2a':(a1W+b1W).toNat+c1W.toNat*2 ^ 64=a1W.toNat+b1W.toNat:=by rw [hc1];exact h2a
  linarith
 have hs0L:=s0.isLt;have hs1L:=s1.isLt
 have hs2L:s2.toNat ≤ 2:=by
  have hP2:2*P_F ≤ 3*2 ^ 128:=by dc
  have hab:a+b < 3*2 ^ 128:=by linarith
  by_contra hgt
  have:3 ≤ s2.toNat:=Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  linarith
 set t0:Word:=18446744073707454465#64
 set t1:Word:=1008806316530991103#64
 have ht0_val:t0.toNat=P_F % 2 ^ 64:=by dc
 have ht1_val:t1.toNat=P_F / 2 ^ 64 % 2 ^ 64:=by dc
 have hP_parts:P_F=(P_F % 2 ^ 64)+(P_F / 2 ^ 64 % 2 ^ 64)*2 ^ 64+1*2 ^ 128:=by dc
 obtain ⟨hsub_eq,hor_eq,hor_le⟩:=sub_2limbs_id s0 s1 t0 t1
 set bor14:Word:=((if BitVec.ult s1 t1=true then (1:Word) else 0) |||
  (if BitVec.ult (s1 - t1) (if BitVec.ult s0 t0=true then (1:Word) else 0)=true then (1:Word) else 0))+1#64
 have hbor14:bor14.toNat=1+(if s1.toNat < t1.toNat then 1 else 0) +
     (if (s1 - t1).toNat < (if BitVec.ult s0 t0=true then (1:Word) else 0).toNat then 1 else 0):=by
  dsimp only [bor14]
  rw [BVA,hor_eq,show (1#64:Word).toNat=1 from rfl,NML (by linarith)]
  ring
 have hbor_le:bor14.toNat ≤ 2:=by linarith
 have hsub_tot:(s0 - t0).toNat+(s1 - t1 - if BitVec.ult s0 t0=true then (1:Word) else 0).toNat*2 ^ 64 +
     P_F+s2.toNat*2 ^ 128=a+b+bor14.toNat*2 ^ 128:=by
  linarith
 have hsub_lo_lt:(s0 - t0).toNat+(s1 - t1 - if BitVec.ult s0 t0=true then (1:Word) else 0).toNat*2 ^ 64 < 2 ^ 128:=by
  have:=(s0 - t0).isLt
  have:=(s1 - t1 - if BitVec.ult s0 t0=true then (1:Word) else 0).isLt
  linarith
 have hneg0:∀ x:Word,x+2097151#64=x - t0:=fun x => by
  rw [BitVec.sub_eq_add_neg,show (-t0:Word)=2097151#64 by dc]
 have hneg1:∀ x:Word,x+17437937757178560513#64=x - t1:=fun x => by
  rw [BitVec.sub_eq_add_neg,show (-t1:Word)=17437937757178560513#64 by dc]
 simp only [Result.toState,SGR,s54AmA.res,RegFile.get,E.eval,BinOp.eval,
  h10,h11,h12,h14,h15,h16,hneg0,hneg1]
 refine ⟨hsum,hs2L,?_,hbor_le,?_⟩
 · intro hgeP
   change (s0 - t0).toNat+(s1 - t1 - if BitVec.ult s0 t0=true then (1:Word) else 0).toNat*2 ^ 64 +
       (s2.toNat - bor14.toNat)*2 ^ 128=a+b - P_F
   have hle:bor14.toNat ≤ s2.toNat:=by
    by_contra hlt;have:s2.toNat+1 ≤ bor14.toNat:=Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt);linarith
   have:(s2.toNat - bor14.toNat)*2 ^ 128+bor14.toNat*2 ^ 128=s2.toNat*2 ^ 128:=by
    rw [← Nat.right_distrib,Nat.sub_add_cancel hle]
   have hsub:a+b - P_F+P_F=a+b:=Nat.sub_add_cancel hgeP
   linarith
 · change s2.toNat < bor14.toNat <-> a+b < P_F
   constructor <;> intro h
   · have:s2.toNat+1 ≤ bor14.toNat:=Nat.succ_le_of_lt h
     linarith
   · by_contra hge
     have:bor14.toNat ≤ s2.toNat:=Nat.le_of_not_lt hge
     linarith
theorem s54_addmod129_safe (s:MachineState) (hpc:s.pc=S54_PC_addmod129)
    (a b:Nat) (ha:a < P_F) (hb:b < P_F)
    (hA:NatRegs s .x10 .x11 .x12 a) (hB:NatRegs s .x14 .x15 .x16 b) :
    ∃ t k cyc,k ≤ 28 /\ cyc ≤ 28 /\ SafeSteps s54KgImage s k cyc t /\
     t.pc=s.getReg .x1 &&& ~~~1#64 /\
     NatRegs t .x10 .x11 .x12 ((a+b) % P_F) /\
     RegsPreserved s54AmClob s t /\ (∀ addr,t.getMem addr=s.getMem addr):=by
 have hP:P_F=135*2 ^ 121 - 2 ^ 21+1:=rfl
 have ha0:(s.getReg .x10).toNat=a % 2 ^ 64:=by rw [hA.1,BVO]
 have ha1:(s.getReg .x11).toNat=a / 2 ^ 64 % 2 ^ 64:=by rw [hA.2.1,BVO]
 have ha2:(s.getReg .x12).toNat=a / 2 ^ 128:=by rw [hA.2.2,BVN (by om)]
 have hb0:(s.getReg .x14).toNat=b % 2 ^ 64:=by rw [hB.1,BVO]
 have hb1:(s.getReg .x15).toNat=b / 2 ^ 64 % 2 ^ 64:=by rw [hB.2.1,BVO]
 have hb2:(s.getReg .x16).toNat=b / 2 ^ 128:=by rw [hB.2.2,BVN (by om)]
 have hsum_a:(s.getReg .x10).toNat+(s.getReg .x11).toNat*2 ^ 64+(s.getReg .x12).toNat*2 ^ 128=a:=by
  rw [ha0,ha1,ha2];om
 have hsum_b:(s.getReg .x14).toNat+(s.getReg .x15).toNat*2 ^ 64+(s.getReg .x16).toNat*2 ^ 128=b:=by
  rw [hb0,hb1,hb2];om
 have ha2L:(s.getReg .x12).toNat ≤ 1:=by rw [ha2];om
 have hb2L:(s.getReg .x16).toNat ≤ 1:=by rw [hb2];om
 have hA_run:=symRun_safe_sound s54AmA
  (by have h:=CodeAt.sub codeAt_addmod129 0 24 (by decide +kernel);rwa [BVZ] at h)
  s hpc trivial
 have rA:RegsPreserved s54AmClob s (s54AmA.res.toState s):=SymState.regsPreserved rfl s _
 have mA:∀ addr,(s54AmA.res.toState s).getMem addr=s.getMem addr:=SymState.memEq_of_nil rfl s _
 have pu_pc:(s54AmA.res.toState s).pc =
     if BitVec.ult ((s54AmA.res.toState s).getReg .x12) ((s54AmA.res.toState s).getReg .x14)=true
     then S54_PC_addmod129+W64 (4*27) else S54_PC_addmod129+96#64:=by
  simp only [Result.toState,SPC,SGR,s54AmA.res,RegFile.get,E.eval,BinOp.eval,CmpOp.eval]
  rfl
 obtain ⟨hsum,hu12_le,hu_eq,hu_14,hu_iff⟩ :
     ((s54AmA.res.toState s).getReg .x10).toNat+((s54AmA.res.toState s).getReg .x11).toNat*2 ^ 64+((s54AmA.res.toState s).getReg .x12).toNat*2 ^ 128=a+b /\
     ((s54AmA.res.toState s).getReg .x12).toNat ≤ 2 /\
     (P_F ≤ a+b -> ((s54AmA.res.toState s).getReg .x28).toNat+((s54AmA.res.toState s).getReg .x30).toNat*2 ^ 64 +
      (((s54AmA.res.toState s).getReg .x12).toNat - ((s54AmA.res.toState s).getReg .x14).toNat)*2 ^ 128=a+b - P_F) /\
     ((s54AmA.res.toState s).getReg .x14).toNat ≤ 2 /\
     (((s54AmA.res.toState s).getReg .x12).toNat < ((s54AmA.res.toState s).getReg .x14).toNat <-> a+b < P_F) :=
  s54_amA_val (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x14) (s.getReg .x15) (s.getReg .x16)
   a b ha hb hsum_a hsum_b ha2L hb2L s rfl rfl rfl rfl rfl rfl
 generalize s54AmA.res.toState s=u at hA_run rA mA pu_pc hsum hu12_le hu_eq hu_14 hu_iff
 have hu10:=(u.getReg .x10).isLt;have hu11:=(u.getReg .x11).isLt
 by_cases hlt:a+b < P_F
 · have hult:BitVec.ult (u.getReg .x12) (u.getReg .x14)=true:=by
    simp [BitVec.ult];exact hu_iff.mpr hlt
   have pu:u.pc=S54_PC_addmod129+W64 (4*27):=by rw [pu_pc,hult];rfl
   have hret:=SafeSteps.of_ret codeAt_addmod129 27 rfl u pu
   have hmod:(a+b) % P_F=a+b:=NML hlt
   refine ⟨_,24+1,25,by om,?_,(hA_run.trans hret),
    by change u.getReg .x1 &&& ~~~1#64=_;rw [rA .x1 (by dc)],
    ?_,fun r hr => (MGR ..).trans (rA r hr),
    fun addr => (MGM ..).trans (mA addr)⟩
   · exact (by decide:s54AmA.res.cycles+1 ≤ 28)
   · rw [hmod,← hsum]
     refine ⟨BVE (by rw [MGR,BVO];om),
      BVE (by rw [MGR,BVO];om),
      BVE (by rw [MGR,BVO];om)⟩
 · have hge:P_F ≤ a+b:=by om
   have hult:BitVec.ult (u.getReg .x12) (u.getReg .x14)=false :=
    Bool.eq_false_iff.mpr fun h => hlt (hu_iff.mp (by simpa [BitVec.ult] using h))
   have hle_14:(u.getReg .x14).toNat ≤ (u.getReg .x12).toNat :=
    Nat.not_lt.mp fun h => hlt (hu_iff.mp h)
   have pu:u.pc=S54_PC_addmod129+96#64:=by rw [pu_pc,hult];rfl
   have hB_run:=symRun_safe_sound s54AmB (CodeAt.sub codeAt_addmod129 24 3 (by decide +kernel)) u pu trivial
   have rB:RegsPreserved [.x10,.x11,.x12] u (s54AmB.res.toState u):=SymState.regsPreserved rfl u _
   have mB:∀ addr,(s54AmB.res.toState u).getMem addr=u.getMem addr:=SymState.memEq_of_nil rfl u _
   have pv_pc:(s54AmB.res.toState u).pc=S54_PC_addmod129+W64 (4*27):=rfl
   have hv_10:(s54AmB.res.toState u).getReg .x10=u.getReg .x28:=rfl
   have hv_11:(s54AmB.res.toState u).getReg .x11=u.getReg .x30:=rfl
   have hv_12:((s54AmB.res.toState u).getReg .x12).toNat=(u.getReg .x12).toNat - (u.getReg .x14).toNat:=by
    simp only [Result.toState,SGR,s54AmB.res,RegFile.get,E.eval,BinOp.eval]
    rw [BitVec.toNat_sub];om
   generalize s54AmB.res.toState u=v at hB_run rB mB pv_pc hv_10 hv_11 hv_12
   have hret:=SafeSteps.of_ret codeAt_addmod129 27 rfl v pv_pc
   have hmod:(a+b) % P_F=a+b - P_F:=by rw [Nat.mod_eq_sub_mod hge];exact NML (by om)
   have hu28:=(u.getReg .x28).isLt;have hu30:=(u.getReg .x30).isLt
   refine ⟨_,24+3+1,_,by om,?_,((hA_run.trans hB_run).trans hret),
    by change v.getReg .x1 &&& ~~~1#64=_;rw [rB .x1 (by dc),rA .x1 (by dc)],
    ?_,fun r hr => (MGR ..).trans ((rB r (not_mem_sub (by dc) hr)).trans (rA r hr)),
    fun addr => (MGM ..).trans ((mB addr).trans (mA addr))⟩
   · exact (by decide:s54AmA.res.cycles+s54AmB.res.cycles+1 ≤ 28)
   · rw [hmod,← hu_eq hge]
     refine ⟨BVE (by rw [MGR,hv_10,BVO];om),
      BVE (by rw [MGR,hv_11,BVO];om),
      BVE (by rw [MGR,hv_12,BVO];om)⟩

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
abbrev S54_TAB_LO:Nat:=0x5b8000
abbrev S54_TAB_HI:Nat:=0xddf000
abbrev S54_ENT_HI:Nat:=0x58c000
abbrev S54_SP_F:Nat:=KG_SP69 - 144
def s54W (d j:Nat):Word:=s54MsWords.getD (8*d+j) 0
def s54N (d j:Nat):Nat:=(s54W d j).toNat
def s54H (d:Nat):Nat:=min (2 ^ (d+1)) 824
def s54Mod (i:Nat):Nat:=if i < 206 then mMod 3 i.log2 else 1
def s54Sh (i:Nat):Nat:=s54N i.log2 5
def s54Alloc (i:Nat):Nat:=2 ^ (s54Sh i - 3)
def s54Cap (i:Nat):Nat:=if 206 ≤ i /\ i < 256 then 13 else s54N i.log2 2
def s54E (d:Nat):Nat:=(s54N d 1*2 ^ d+s54N d 0) % 2 ^ 64
def s54L (d:Nat):Nat:=(2 ^ d*2 ^ s54N d 5+s54N d 4) % 2 ^ 64
def s54U (d:Nat):Nat:=(2 ^ d*2 ^ s54N d 5+s54N d 7) % 2 ^ 64
def s54T (nds:List (List Node)):Tab where
 tip0:=412
 extra:=8
 R:=5
 few:=false
 w d j:=if d=9 /\ j=6 then msWords.getD (msOffset 3+(8*9+6)) 0 else s54W d j
 eb i:=s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1
 lb i:=s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
 ub i:=s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
 bt i:=s54Mod i
 cap i:=s54Cap i
 F:=S54_SP_F
 tb:=KG_SP69
 hp:=0x50000
 x2:=0#64
 inputs:={ ends:=nds }
structure S54RowP (d:Nat):Prop where
 sh_lo:3 ≤ s54N d 5
 sh_hi:s54N d 5 < 64
 cap1:1 ≤ s54N d 2
 cap2:s54N d 2 ≤ 11264
 cap4:2 ≤ d -> 2*s54N d 2 ≤ 6144
 room:2 ^ d < 412 -> 48*s54N d 2 ≤ s54N d 1
 roomT:120 ≤ s54N d 1
 mod1:1 ≤ mMod 3 d
 mod_alloc:mMod 3 d ≤ 2 ^ (s54N d 5 - 3)
 mod_20:mMod 3 d ≤ 2 ^ 20
 al1:s54N d 1 % 8=0
 al2:s54E d % 8=0
 al4:s54L d % 8=0
 al5:s54U d % 8=0
 e0:0x190000 ≤ s54E d
 e1:s54E d+(s54H d - 2 ^ d)*s54N d 1 ≤ S54_ENT_HI
 l0:S54_TAB_LO ≤ s54L d
 lu:s54L d ≤ s54U d
 u1:s54U d+(s54H d - 2 ^ d)*2 ^ s54N d 5 ≤ S54_TAB_HI
 one:d=1 -> s54U d=s54L d
 two:2 ≤ d -> s54L d+(s54H d - 2 ^ d)*2 ^ s54N d 5 ≤ s54U d
 w3_eq:d < 8 -> s54N d 3=mMod 3 d+(if mMod 3 d=36 then 16*2 ^ 32 else 0)
theorem s54RowP_iff (d:Nat):S54RowP d <->
    (3 ≤ s54N d 5 /\ s54N d 5 < 64 /\ 1 ≤ s54N d 2 /\ s54N d 2 ≤ 11264 /\ (2 ≤ d -> 2*s54N d 2 ≤ 6144) /\
     (2 ^ d < 412 -> 48*s54N d 2 ≤ s54N d 1) /\ 120 ≤ s54N d 1 /\ 1 ≤ mMod 3 d /\
     mMod 3 d ≤ 2 ^ (s54N d 5 - 3) /\ mMod 3 d ≤ 2 ^ 20 /\ s54N d 1 % 8=0 /\ s54E d % 8=0 /\
     s54L d % 8=0 /\ s54U d % 8=0 /\ 0x190000 ≤ s54E d /\
     s54E d+(s54H d - 2 ^ d)*s54N d 1 ≤ S54_ENT_HI /\ S54_TAB_LO ≤ s54L d /\
     s54L d ≤ s54U d /\ s54U d+(s54H d - 2 ^ d)*2 ^ s54N d 5 ≤ S54_TAB_HI /\
     (d=1 -> s54U d=s54L d) /\ (2 ≤ d -> s54L d+(s54H d - 2 ^ d)*2 ^ s54N d 5 ≤ s54U d) /\
     (d < 8 -> s54N d 3=mMod 3 d+(if mMod 3 d=36 then 16*2 ^ 32 else 0))) :=
 ⟨fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩ =>
  ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩,
  fun ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩ =>
   ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,b1,b2,b3,b4,b5,b6,b7,b8,b9,c1,c2,c3⟩⟩
instance (d:Nat):Decidable (S54RowP d):=decidable_of_iff _ (s54RowP_iff d).symm
theorem s54_rows_ok:∀ d < 10,1 ≤ d -> S54RowP d:=by decide +kernel
def S54RowQ (d' d:Nat):Prop :=
 1 ≤ d -> d < d' -> d' < 10 ->
  s54E d+(s54H d - 2 ^ d)*s54N d 1 ≤ s54E d' /\
  s54U d+(s54H d - 2 ^ d)*2 ^ s54N d 5 ≤ s54L d'
instance (d' d:Nat):Decidable (S54RowQ d' d):=by unfold S54RowQ;infer_instance
theorem s54_rows_apart:∀ d' < 10,∀ d < 10,S54RowQ d' d:=by decide +kernel
theorem s54_nodeRow {i:Nat} (hi:2 ≤ i /\ i < 824) :
    S54RowP i.log2 /\ 1 ≤ i.log2 /\ i.log2 < 10 /\ 2 ^ i.log2 ≤ i /\ i < s54H i.log2:=by
 have h1:=Nat.log2_self_le (by om:i ≠ 0)
 have h2:i < 2 ^ (i.log2+1):=Nat.lt_log2_self
 have h4:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
 have h5:1 ≤ i.log2:=(Nat.le_log2 (by om)).mpr (by om)
 exact ⟨s54_rows_ok _ h4 h5,h5,h4,h1,by unfold s54H;omega⟩
def S54Own (T:Tab) (j a:Nat):Prop :=
 (Tab.sa j ≤ a /\ a < Tab.sa j+32) \/
 (T.Nd j /\ ((T.eb j ≤ a /\ a < T.eb j+24*T.room j) \/
  (T.lb j ≤ a /\ a < T.lb j+8*s54Alloc j) \/
  (T.ub j ≤ a /\ a < T.ub j+8*s54Alloc j)))
theorem s54T_tip0 (nds:List (List Node)):(s54T nds).tip0=412:=rfl
theorem s54_room_le (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    (s54T nds).room i ≤ 22528 /\ 1 ≤ (s54T nds).room i /\
    (4 ≤ i -> (s54T nds).room i ≤ 6144) /\ 24*(s54T nds).room i ≤ s54N i.log2 1:=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 simp only [Tab.room,s54T]
 by_cases hlt:i < 412
 · simp only [hlt,↓reduceIte]
   have hrm:=r.room (by om)
   have c1:=r.cap1;have c2:=r.cap2
   unfold s54Cap
   split_ifs with h206
   · have:2 ≤ i.log2:=(Nat.le_log2 (by om)).mpr (by om)
     have:=r.cap4 this
     have hlog7:i.log2=7:=(Nat.log2_eq_iff (by om)).2 ⟨by om,by omega⟩
     have h624:624 ≤ s54N i.log2 1:=by rw [hlog7];dc
     om
   · refine ⟨by om,by om,fun h4' => ?_,by omega⟩
     have:2 ≤ i.log2:=(Nat.le_log2 (by om)).mpr (by om)
     exact r.cap4 this
 · simp only [hlt,↓reduceIte]
   have:=r.roomT
   refine ⟨by om,by om,fun _ => by om,by omega⟩
theorem s54_eb_ok (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    (s54T nds).w i.log2 1*W64 i+(s54T nds).w i.log2 0=W64 ((s54T nds).eb i) /\
    (s54T nds).eb i % 8=0 /\ 0x190000 ≤ (s54T nds).eb i /\
    (s54T nds).eb i+24*(s54T nds).room i ≤ S54_ENT_HI:=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 have hr:=s54_room_le nds hi
 have s1:=Sr.slot (w:=s54N i.log2 1) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
 have e_eq:(s54T nds).eb i=s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1:=rfl
 have e_lo:=r.e0;have e_hi:=r.e1
 have m1:(i - 2 ^ i.log2)*s54N i.log2 1 % 8=0:=by rw [Nat.mul_mod,r.al1];simp
 have e_al:(s54T nds).eb i % 8=0:=by rw [e_eq];have:=r.al2;om
 have w_eq:(s54T nds).w i.log2 1*W64 i+(s54T nds).w i.log2 0 =
     W64 ((s54T nds).eb i):=by
  have w1:(s54T nds).w i.log2 1=W64 (s54N i.log2 1):=by
   dsimp only [s54T];simp only [Nat.reduceEqDiff,and_false,↓reduceIte]
   unfold s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have w0:(s54T nds).w i.log2 0=W64 (s54N i.log2 0):=by
   dsimp only [s54T];simp only [Nat.reduceEqDiff,and_false,↓reduceIte]
   unfold s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [w1,w0,e_eq,← BitVec.ofNat_mul,bv_ofNat_add]
  have hlin:=Sr.linW h3 (w:=s54N i.log2 1) (v:=s54N i.log2 0)
  have hmod:W64 (s54N i.log2 1*2 ^ i.log2+s54N i.log2 0)=W64 (s54E i.log2):=by
   apply BVE
   rw [BVO,BVO,show s54E i.log2=(s54N i.log2 1*2 ^ i.log2+s54N i.log2 0) % 2 ^ 64 by
    unfold s54E;rw [Nat.mul_comm]]
   simp
  apply BVE
  simp only [BVO]
  have:=congrArg BitVec.toNat hmod
  simp only [BVO] at this
  rw [hlin,← Nat.mod_add_mod,this,Nat.mod_add_mod]
 exact ⟨w_eq,e_al,by om,by omega⟩
private theorem s54_sh_pow {d:Nat} (hd:3 ≤ s54N d 5):2 ^ s54N d 5=8*2 ^ (s54N d 5 - 3):=by
 obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hd
 rw [hk,Nat.add_comm 3 k,pow_add,show 2 ^ 3=8 from rfl,Nat.mul_comm];simp
theorem s54_lb_ok (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    (W64 i <<< s54Sh i)+(s54T nds).w i.log2 4=W64 ((s54T nds).lb i) /\
    (s54T nds).lb i % 8=0 /\ S54_TAB_LO ≤ (s54T nds).lb i /\
    (s54T nds).lb i+8*s54Alloc i ≤ S54_TAB_HI:=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 have s2:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
 have hsh:=s54_sh_pow r.sh_lo
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hw4:(s54T nds).w i.log2 4=W64 (s54N i.log2 4):=by
  dsimp only [s54T];simp only [Nat.reduceEqDiff,and_false,↓reduceIte]
  unfold s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
 have ha:(W64 i <<< s54Sh i)+(s54T nds).w i.log2 4=W64 ((s54T nds).lb i):=by
  rw [hw4]
  have hsw:=Sr.shiftW r.sh_hi h3 (v:=s54N i.log2 4)
  have hp:(2 ^ i.log2*2 ^ s54N i.log2 5+s54N i.log2 4) % 2 ^ 64=s54L i.log2:=rfl
  rw [hp] at hsw
  exact hsw
 have hm8:2 ^ s54N i.log2 5 % 8=0:=by rw [hsh];om
 have hal:(s54T nds).lb i % 8=0:=by
  change (s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5) % 8=0
  have:=r.al4
  rw [Nat.add_mod,Nat.mul_mod,hm8];simp [this]
 have hlo:S54_TAB_LO ≤ (s54T nds).lb i:=by
  change S54_TAB_LO ≤ s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
  have:=r.l0;om
 have hhi:(s54T nds).lb i+8*s54Alloc i ≤ S54_TAB_HI:=by
  change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) ≤ S54_TAB_HI
  have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hsh.symm
  have:=r.lu;have:=r.u1;om
 exact ⟨ha,hal,hlo,hhi⟩
theorem s54_ub_ok (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    (W64 i <<< s54Sh i)+(s54T nds).w i.log2 7=W64 ((s54T nds).ub i) /\
    (s54T nds).ub i % 8=0 /\ S54_TAB_LO ≤ (s54T nds).ub i /\
    (s54T nds).ub i+8*s54Alloc i ≤ S54_TAB_HI:=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 have s2:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
 have hsh:=s54_sh_pow r.sh_lo
 have hw7:(s54T nds).w i.log2 7=W64 (s54N i.log2 7):=by
  dsimp only [s54T];simp only [Nat.reduceEqDiff,and_false,↓reduceIte]
  unfold s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
 have ha:(W64 i <<< s54Sh i)+(s54T nds).w i.log2 7=W64 ((s54T nds).ub i):=by
  rw [hw7]
  have hsw:=Sr.shiftW r.sh_hi h3 (v:=s54N i.log2 7)
  have hp:(2 ^ i.log2*2 ^ s54N i.log2 5+s54N i.log2 7) % 2 ^ 64=s54U i.log2:=rfl
  rw [hp] at hsw
  exact hsw
 have hm8:2 ^ s54N i.log2 5 % 8=0:=by rw [hsh];om
 have hal:(s54T nds).ub i % 8=0:=by
  change (s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5) % 8=0
  have:=r.al5
  rw [Nat.add_mod,Nat.mul_mod,hm8];simp [this]
 have hlo:S54_TAB_LO ≤ (s54T nds).ub i:=by
  change S54_TAB_LO ≤ s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
  have:=r.l0;have:=r.lu;om
 have hhi:(s54T nds).ub i+8*s54Alloc i ≤ S54_TAB_HI:=by
  change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) ≤ S54_TAB_HI
  have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hsh.symm
  have:=r.u1;om
 exact ⟨ha,hal,hlo,hhi⟩
theorem s54_lu_ok (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    (4 ≤ i -> (s54T nds).lb i+8*s54Alloc i ≤ (s54T nds).ub i) /\
    (i < 4 -> (s54T nds).ub i=(s54T nds).lb i):=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 have hsh:=s54_sh_pow r.sh_lo
 constructor
 · intro h4'
   have hd2:2 ≤ i.log2:=(Nat.le_log2 (by om)).mpr (by om)
   have ht:=r.two hd2
   have hs:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
   change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) ≤
    s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
   have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hsh.symm
   om
 · intro h4'
   have hd1:i.log2=1:=(Nat.log2_eq_iff (by om)).2 ⟨by om,by omega⟩
   change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 =
    s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5
   rw [r.one hd1]
private theorem s54_xor_one_aux:∀ i < 824,2 ≤ i -> (i ^^^ 1).log2=i.log2 /\ (i < 206 <-> i ^^^ 1 < 206):=by
 decide +kernel
theorem s54_mod_ok (nds:List (List Node)) {i:Nat} (hi:(s54T nds).Nd i) :
    1 ≤ s54Mod i /\ s54Mod i ≤ s54Alloc i /\ s54Mod (i ^^^ 1)=s54Mod i /\ s54Mod i ≤ 2 ^ 20 /\
    (i < 206 -> (s54T nds).w i.log2 3=W64 (s54Mod i+(if s54Mod i=36 then 16*2 ^ 32 else 0))):=by
 have hi':2 ≤ i /\ i < 824:=hi
 obtain ⟨r,h1,h2,h3,h4⟩:=s54_nodeRow hi'
 have ⟨hlog,hxor⟩:=s54_xor_one_aux i hi'.2 hi'.1
 refine ⟨?_,?_,?_,?_,?_⟩
 · unfold s54Mod;split_ifs;exact r.mod1;exact le_rfl
 · unfold s54Mod s54Alloc s54Sh
   split_ifs
   · exact r.mod_alloc
   · exact Nat.one_le_two_pow
 · unfold s54Mod;rw [hlog];by_cases h:i < 206 <;> simp [h,show (i ^^^ 1 < 206) <-> (i < 206) from hxor.symm]
 · unfold s54Mod;split_ifs;exact r.mod_20;dc
 · intro hlt
   have hd8:i.log2 < 8:=(Nat.log2_lt (by om)).mpr (by om)
   have hw3:=r.w3_eq hd8
   unfold s54Mod;rw [if_pos hlt]
   dsimp only [s54T];simp only [Nat.reduceEqDiff,and_false,↓reduceIte]
   have:s54W i.log2 3=W64 (s54N i.log2 3):=by
    unfold s54N;rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
   rw [this,hw3]
theorem s54Own_range (nds:List (List Node)) {j a:Nat} (hj:j < 824) (h:S54Own (s54T nds) j a) :
    0x110000 ≤ a /\ a < S54_TAB_HI:=by
 rcases h with h | ⟨nd,h1 | h1 | h1⟩
 · simp only [Tab.sa,S54_TAB_HI] at h ⊢;om
 · have:=s54_eb_ok nds nd;simp only [S54_ENT_HI,S54_TAB_HI] at *;om
 · have:=s54_lb_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
 · have:=s54_ub_ok nds nd;simp only [S54_TAB_LO,S54_TAB_HI] at *;om
theorem s54Own_scr (nds:List (List Node)) {j a:Nat} (hj:j < 824) (h:S54Own (s54T nds) j a) :
    ¬ Scr (s54T nds) a /\ a < MEMORY_BYTES:=by
 have h1:=s54Own_range nds hj h
 simp only [Scr,s54T,S54_SP_F,KG_SP69,MEMORY_BYTES,S54_TAB_HI] at h1 ⊢
 om
private theorem nat_log2_mono {a b:Nat} (h:a ≤ b):a.log2 ≤ b.log2:=by
 rcases Nat.eq_zero_or_pos a with rfl | ha
 · simp
 · exact (Nat.le_log2 (by om)).mpr (((Nat.le_log2 (by om)).mp le_rfl).trans h)
theorem s54T_sep (nds:List (List Node)) :
    ∀ i j a,1 ≤ i -> i < 824 -> 1 ≤ j -> j < 824 -> S54Own (s54T nds) i a -> S54Own (s54T nds) j a -> i=j:=by
 suffices key:∀ i j a,1 ≤ i -> i < 824 -> 1 ≤ j -> j < 824 -> i < j ->
     S54Own (s54T nds) i a -> S54Own (s54T nds) j a -> False by
  intro i j a h1 h2 h3 h4 ha hb
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim (key i j a h1 h2 h3 h4 hlt ha hb)
  · exact heq
  · exact False.elim (key j i a h3 h4 h1 h2 hgt hb ha)
 intro i j a hi1 hi2 hj1 hj2 hij ha hb
 rcases ha with h1 | ⟨ni,h1 | h1 | h1⟩ <;> rcases hb with h2 | ⟨nj,h2 | h2 | h2⟩
 · simp only [Tab.sa] at h1 h2;om
 · simp only [Tab.sa] at h1;have:=s54_eb_ok nds nj;om
 · simp only [Tab.sa] at h1;have:=s54_lb_ok nds nj;simp only [S54_TAB_LO] at *;om
 · simp only [Tab.sa] at h1;have:=s54_ub_ok nds nj;simp only [S54_TAB_LO] at *;om
 · simp only [Tab.sa] at h2;have:=s54_eb_ok nds ni;om
 ·
  have ei:=s54_eb_ok nds ni;have ej:=s54_eb_ok nds nj
  have rm:=(s54_room_le nds ni).2.2.2
  obtain ⟨ri,_,hi9,hi3,hi4⟩:=s54_nodeRow ni
  obtain ⟨rj,_,hj9,hj3,hj4⟩:=s54_nodeRow nj
  have hlog:i.log2 ≤ j.log2:=nat_log2_mono hij.le
  rcases lt_or_eq_of_le hlog with hlt | heq
  · have ha':=(s54_rows_apart j.log2 hj9 i.log2 hi9 (by om) hlt hj9).1
    have sl:=Sr.slot (w:=s54N i.log2 1) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
    change s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1 ≤ a /\ a < s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1+24*(s54T nds).room i at h1
    change s54E j.log2+(j - 2 ^ j.log2)*s54N j.log2 1 ≤ a /\ _ at h2
    om
  · have:i+1 ≤ j:=hij
    have sl:(i - 2 ^ i.log2)*s54N i.log2 1+s54N i.log2 1 ≤ (j - 2 ^ i.log2)*s54N i.log2 1:=by
     rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by om)
    change s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1 ≤ a /\ a < s54E i.log2+(i - 2 ^ i.log2)*s54N i.log2 1+24*(s54T nds).room i at h1
    change s54E j.log2+(j - 2 ^ j.log2)*s54N j.log2 1 ≤ a /\ _ at h2
    rw [← heq] at h2
    om
 · have:=s54_eb_ok nds ni;have:=s54_lb_ok nds nj;simp only [S54_ENT_HI,S54_TAB_LO] at *;om
 · have:=s54_eb_ok nds ni;have:=s54_ub_ok nds nj;simp only [S54_ENT_HI,S54_TAB_LO] at *;om
 · simp only [Tab.sa] at h2;have:=s54_lb_ok nds ni;simp only [S54_TAB_LO] at *;om
 · have:=s54_lb_ok nds ni;have:=s54_eb_ok nds nj;simp only [S54_ENT_HI,S54_TAB_LO] at *;om
 ·
  obtain ⟨ri,_,hi9,hi3,hi4⟩:=s54_nodeRow ni
  obtain ⟨rj,_,hj9,hj3,hj4⟩:=s54_nodeRow nj
  have hlog:i.log2 ≤ j.log2:=nat_log2_mono hij.le
  have hshi:=s54_sh_pow ri.sh_lo
  have hshj:=s54_sh_pow rj.sh_lo
  rcases lt_or_eq_of_le hlog with hlt | heq
  · have ha':=(s54_rows_apart j.log2 hj9 i.log2 hi9 (by om) hlt hj9).2
    have hlu:=ri.lu
    have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
    change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54L j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    om
  · have sl:(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+2 ^ s54N i.log2 5 ≤ (j - 2 ^ i.log2)*2 ^ s54N i.log2 5:=by
     rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by om)
    change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54L j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    rw [← heq] at h2
    om
 ·
  obtain ⟨ri,_,hi9,hi3,hi4⟩:=s54_nodeRow ni
  obtain ⟨rj,_,hj9,hj3,hj4⟩:=s54_nodeRow nj
  have hlog:i.log2 ≤ j.log2:=nat_log2_mono hij.le
  have hshi:=s54_sh_pow ri.sh_lo
  rcases lt_or_eq_of_le hlog with hlt | heq
  · have ha':=(s54_rows_apart j.log2 hj9 i.log2 hi9 (by om) hlt hj9).2
    have hlu:=ri.lu
    have hlu2:=rj.lu
    have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
    change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54U j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    om
  · by_cases hd1:i.log2=1
    · have:i=2 /\ j=3:=by
       have:2 ≤ i /\ i < 4:=⟨ni.1,(Nat.log2_lt (by om)).mp (by om:i.log2 < 2)⟩
       have:2 ≤ j /\ j < 4:=⟨nj.1,(Nat.log2_lt (by om)).mp (by om:j.log2 < 2)⟩
       om
      rcases this with ⟨rfl,rfl⟩
      change s54L 1+0*2 ^ s54N 1 5 ≤ a /\ a < s54L 1+0*2 ^ s54N 1 5+8*2 ^ (s54Sh 2 - 3) at h1
      change s54U 1+1*2 ^ s54N 1 5 ≤ a /\ _ at h2
      have hri1:=ri.one (by dc)
      change s54U 1=s54L 1 at hri1
      rw [hri1] at h2
      have:8*2 ^ (s54Sh 2 - 3)=2 ^ s54N 1 5:=hshi.symm
      om
    · have hd2:2 ≤ i.log2:=by om
      have hlu:=ri.two hd2
      have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
      change s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54L i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
      change s54U j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
      have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
      rw [← heq] at h2
      om
 · simp only [Tab.sa] at h2;have:=s54_ub_ok nds ni;simp only [S54_TAB_LO] at *;om
 · have:=s54_ub_ok nds ni;have:=s54_eb_ok nds nj;simp only [S54_ENT_HI,S54_TAB_LO] at *;om
 ·
  obtain ⟨ri,_,hi9,hi3,hi4⟩:=s54_nodeRow ni
  obtain ⟨rj,_,hj9,hj3,hj4⟩:=s54_nodeRow nj
  have hlog:i.log2 ≤ j.log2:=nat_log2_mono hij.le
  have hshi:=s54_sh_pow ri.sh_lo
  rcases lt_or_eq_of_le hlog with hlt | heq
  · have ha':=(s54_rows_apart j.log2 hj9 i.log2 hi9 (by om) hlt hj9).2
    have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
    change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54L j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    om
  · by_cases hd1:i.log2=1
    · have:i=2 /\ j=3:=by
       have:2 ≤ i /\ i < 4:=⟨ni.1,(Nat.log2_lt (by om)).mp (by om:i.log2 < 2)⟩
       have:2 ≤ j /\ j < 4:=⟨nj.1,(Nat.log2_lt (by om)).mp (by om:j.log2 < 2)⟩
       om
      rcases this with ⟨rfl,rfl⟩
      change s54U 1+0*2 ^ s54N 1 5 ≤ a /\ a < s54U 1+0*2 ^ s54N 1 5+8*2 ^ (s54Sh 2 - 3) at h1
      change s54L 1+1*2 ^ s54N 1 5 ≤ a /\ _ at h2
      have hri1:=ri.one (by dc)
      change s54U 1=s54L 1 at hri1
      rw [hri1] at h1
      have:8*2 ^ (s54Sh 2 - 3)=2 ^ s54N 1 5:=hshi.symm
      om
    · have hd2:2 ≤ i.log2:=by om
      have hlu:=ri.two hd2
      have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show j - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by rw [heq];om)
      have hshj:s54Sh j=s54N i.log2 5:=by unfold s54Sh;rw [← heq]
      change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
      change s54L j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ a < s54L j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5+8*2 ^ (s54Sh j - 3) at h2
      have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
      rw [← heq,hshj] at h2
      om
 ·
  obtain ⟨ri,_,hi9,hi3,hi4⟩:=s54_nodeRow ni
  obtain ⟨rj,_,hj9,hj3,hj4⟩:=s54_nodeRow nj
  have hlog:i.log2 ≤ j.log2:=nat_log2_mono hij.le
  have hshi:=s54_sh_pow ri.sh_lo
  rcases lt_or_eq_of_le hlog with hlt | heq
  · have ha':=(s54_rows_apart j.log2 hj9 i.log2 hi9 (by om) hlt hj9).2
    have hlu:=rj.lu
    have sl:=Sr.slot (w:=2 ^ s54N i.log2 5) (show i - 2 ^ i.log2 < s54H i.log2 - 2 ^ i.log2 by om)
    change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54U j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    om
  · have sl:(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+2 ^ s54N i.log2 5 ≤ (j - 2 ^ i.log2)*2 ^ s54N i.log2 5:=by
     rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ (by om)
    change s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5 ≤ a /\ a < s54U i.log2+(i - 2 ^ i.log2)*2 ^ s54N i.log2 5+8*2 ^ (s54Sh i - 3) at h1
    change s54U j.log2+(j - 2 ^ j.log2)*2 ^ s54N j.log2 5 ≤ a /\ _ at h2
    have:8*2 ^ (s54Sh i - 3)=2 ^ s54N i.log2 5:=hshi.symm
    rw [← heq] at h2
    om
private theorem s54_cap_eq :
    ∀ i < 412,2 ≤ i -> s54Cap i=(Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 {}).cap i:=by
 decide +kernel
private theorem s54_bt_eq :
    ∀ i < 412,1 ≤ i -> s54Mod (2*i)=(Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 {}).bt (2*i):=by
 decide +kernel
private theorem s54_w6_eq :
    ∀ d < 10,
     (if d=9 /\ (6:Nat)=6 then msWords.getD (msOffset 3+(8*9+6)) 0 else s54W d 6) =
      msWords.getD (msOffset 3+(8*d+6)) 0:=by
 decide +kernel
private theorem fits_congr {T1 T2:Tab} {c:Ctx}
    (htip:T2.tip0=T1.tip0) (hfew:T2.few=T1.few)
    (hR:T2.R=T1.R) (hx2:T2.x2=T1.x2) (hin:T2.inputs=T1.inputs)
    (hcap:∀ i,2 ≤ i -> i < T1.tip0 -> T2.cap i=T1.cap i)
    (hbt:∀ i,1 ≤ i -> i < T1.tip0 -> T2.bt (2*i)=T1.bt (2*i))
    (hw:∀ d < 10,T2.w d 6=T1.w d 6) (htip_le:T1.tip0 ≤ 512) :
    ∀ (t:Tr) (i k x:Nat),i < 2*T1.tip0 -> Fits T1 c t i k x -> Fits T2 c t i k x
 | .tip r,i,k,x,hi2,h => by
  obtain ⟨h1,h2,h3,h4,h5⟩:=h
  have hlog:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
  refine ⟨by rw [htip];exact h1,by rw [htip];exact h2,by rw [hR];exact h3,
   by dsimp [Tab.inp] at *;rw [hin];exact h4,fun n hn => ?_⟩
  rw [hR] at hn
  obtain ⟨hfew',l,tree,x',lf,hl,hn',hx,htx,hw',hlf,hlt,hlen,hq⟩:=h5 n hn
  refine ⟨by rw [hfew];exact hfew',l,tree,x',lf,hl,hn',hx,
   by rw [hx2];exact htx,by rw [hw _ hlog];exact hw',
   by rw [htip];exact hlf,by rw [htip];exact hlt,
   by rw [hin];exact hlen,by rw [hin];exact hq⟩
 | .join b n l r,i,k,x,hi2,h => by
  obtain ⟨h1,h2,h3,h4,h5,hl,hr⟩:=h
  have hlog:i.log2 < 10:=(Nat.log2_lt (by om)).mpr (by om)
  refine ⟨h1,by rw [htip];exact h2,fun hne => ?_,?_,h5,
   fits_congr htip hfew hR hx2 hin hcap hbt hw htip_le l (2*i) (k - 1) (2*x) (by om) hl,
   fits_congr htip hfew hR hx2 hin hcap hbt hw htip_le r (2*i+1) (k - 1) (2*x+1) (by om) hr⟩
  · obtain ⟨hc,ha⟩:=h3 hne
    refine ⟨by rw [hcap i (by om) h2];exact hc,?_⟩
    dsimp only [Tab.hdJ] at ha ⊢
    rw [hw _ hlog,hx2]
    exact ha
  · rw [hbt i h1 h2];exact h4
theorem s54T_fits (nds:List (List Node)) (hsz:∀ lf < 412,(nds.getD lf []).length=3) :
    Fits (s54T nds) (htCtx 3 0 nds) (htShape 3) 1 (htHeight 3) 0 :=
 fits_congr (T1:=Sr.TopE.searchTab 3 S54_SP_F KG_SP69 0x50000 0#64 (Sr.TopE.htInputs nds))
  (T2:=s54T nds)
  rfl rfl rfl rfl rfl
  (fun i h2 hlt => s54_cap_eq i hlt h2)
  (fun i h1 hlt => s54_bt_eq i hlt h1)
  s54_w6_eq (by change 412 ≤ 512;dc)
  (htShape 3) 1 (htHeight 3) 0 (by change 1 < 2*412;dc)
  (Sr.TopE.ht_fits (l:=3) (F:=S54_SP_F) (tb:=KG_SP69) (hp:=0x50000) (tree:=0) (by dc) hsz)
def S54Bkts (f:Nat) (s:MachineState) (a eb m:Nat) (es:List PEnt) (L:List Nat):Prop :=
 ∀ x < m,Bkt f s (a+8*x) eb (inResidue m es L x)
theorem S54Bkts.congr {f:Nat} {s t:MachineState} {a eb m n:Nat} {es:List PEnt} {L:List Nat}
    (h:Eqr s t eb (eb+24*n)) (h':Eqr s t a (a+8*m)) (hL:∀ k ∈ L,k < n)
    (hB:S54Bkts f s a eb m es L):S54Bkts f t a eb m es L:=fun x hx =>
 ⟨(h' _ (by om) (by om)).trans (hB x hx).1,
  (hB x hx).2.congr fun k hk => fld_congr h (hL k (List.mem_filter.mp hk).1)⟩
theorem S54Bkts.frameZ {s t:MachineState} {f a eb m n:Nat} {es:List PEnt} {L:List Nat}
    (he:∀ j < n,t.getMem (W64 (eb+24*j+16))=s.getMem (W64 (eb+24*j+16)))
    (hb:∀ x < m,t.getMem (W64 (a+8*x))=s.getMem (W64 (a+8*x)))
    (hL:∀ j ∈ L,j < n) (hB:S54Bkts f s a eb m es L):S54Bkts f t a eb m es L:=fun x hx =>
 ⟨(hb x hx).trans (hB x hx).1,
  Chain.frameZ he _ (fun j hj => hL j (List.mem_of_mem_filter hj)) (hB x hx).2⟩
structure S54NodeL (T:Tab) (s:MachineState) (i rd:Nat) (es:List PEnt):Prop where
 cnt:s.getMem (W64 (Tab.sa i))=W64 es.length
 room:es.length ≤ T.room i
 le:rd ≤ es.length
 ents:EntsAt s (T.eb i) es
 nx:∀ j < es.length,rd ≤ j -> fld 32 s (T.eb i) j=0
 us:∀ j < es.length,fld 48 s (T.eb i) j=0 \/ fld 48 s (T.eb i) j=1 /\ Twin es j
 bk:S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)
def S54LazyAt (T:Tab) (s:MachineState):Tr -> Nat -> Nat -> PSt -> Prop
 | .tip r,i,rd,.tip es => S54NodeL T s i rd es /\ es.length ≤ r /\ ∀ e ∈ es,e.li=0 /\ e.ri=0
 | .join _ _ tl tr,i,rd,.join es l r st q => (i ≠ 1 -> S54NodeL T s i rd es) /\
     s.getMem (W64 (Tab.sa i+8))=W64 st /\ WaitAt T s i st q /\
     (∀ e ∈ es,e.li < l.es.length /\ e.ri < r.es.length) /\ (∀ p ∈ q,p.1 < l.es.length /\ p.2 < r.es.length) /\
     S54LazyAt T s tl (2*i) (min ((st+1) / 2) l.es.length) l /\
     S54LazyAt T s tr (2*i+1) (min (st / 2) r.es.length) r
 | _,_,_,_ => False
def S54UseB (T:Tab) (s:MachineState) (i:Nat) (es:List PEnt) (us:List Nat):Prop :=
 if i % 2=0 then Bkt 48 s (T.ub i) (T.eb i) us
 else S54Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us
structure S54NodeD (T:Tab) (s:MachineState) (i rd:Nat) (es:List PEnt) (nF:Nat) (us:List Nat):Prop where
 cnt:s.getMem (W64 (Tab.sa i))=W64 es.length
 full:s.getMem (W64 (Tab.sa i+8))=W64 nF
 room:es.length ≤ T.room i
 rdl:rd ≤ nF
 le:nF ≤ es.length
 ents:EntsAt s (T.eb i) es
 lt:∀ j ∈ us,j < es.length
 nodup:us.Nodup
 use:S54UseB T s i es us
 nx:4 ≤ i -> ∀ j < es.length,rd ≤ j -> fld 32 s (T.eb i) j=0
 bk:4 ≤ i -> S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)
structure S54NodeK (T:Tab) (s:MachineState) (i rd:Nat) (es:List PEnt):Prop where
 cnt:s.getMem (W64 (Tab.sa i))=W64 es.length
 room:es.length ≤ T.room i
 le:rd ≤ es.length
 ents:EntsAt s (T.eb i) es
 nx:∀ j < es.length,rd ≤ j -> fld 32 s (T.eb i) j=0
 bk:S54Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)
def S54Same (T:Tab) (A:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr T a -> ¬ A a -> t.getMem (W64 a)=s.getMem (W64 a)
def S54Keep (T:Tab) (s t:MachineState):Prop :=
 RegsPreserved allClob s t /\
 MemEqOutside [(0x1000,0x1060),(0x110000,S54_TAB_HI),(T.F+112,T.F+144)] s t
def S54SubO (T:Tab) (i a:Nat):Prop:=∃ j,Sub i j /\ j < 2*T.tip0 /\ S54Own T j a
abbrev S54Wr (T:Tab):List (Nat × Nat) :=
 [(0x1000,0x1060),(0x70000,0x84c00),(0x110000,S54_TAB_HI),(T.F+112,T.F+144)]
def S54Chg (T:Tab) (S:Nat -> Prop) (s t:MachineState):Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr T a ->
  (∀ j,1 ≤ j -> j < 2*T.tip0 -> S j -> ¬ S54Own T j a) ->
  t.getMem (W64 a)=s.getMem (W64 a)
theorem S54Same.trans {T:Tab} {A:Nat -> Prop} {s t u:MachineState}
    (h:S54Same T A s t) (h':S54Same T A t u):S54Same T A s u :=
 fun a ha h1 h2 => (h' a ha h1 h2).trans (h a ha h1 h2)
theorem S54Same.mono {T:Tab} {A B:Nat -> Prop} {s t:MachineState}
    (h:S54Same T A s t) (hA:∀ a,A a -> B a):S54Same T B s t :=
 fun a ha h1 h2 => h a ha h1 fun h3 => h2 (hA a h3)
theorem S54Same.of_eq {T:Tab} {A:Nat -> Prop} {s t:MachineState}
    (h:∀ a,t.getMem a=s.getMem a):S54Same T A s t :=
 fun _ _ _ _ => h _
theorem S54Same.own {nds:List (List Node)} {A:Nat -> Prop} {s t:MachineState}
    (h:S54Same (s54T nds) A s t) {j:Nat} (hj:j < 824) {a:Nat}
    (ho:S54Own (s54T nds) j a) (hA:¬ A a) :
    t.getMem (W64 a)=s.getMem (W64 a) :=
 h a (s54Own_scr nds hj ho).2 (s54Own_scr nds hj ho).1 hA
theorem S54Keep.trans {T:Tab} {s t u:MachineState} (h:S54Keep T s t) (h':S54Keep T t u) :
    S54Keep T s u :=
 ⟨h.1.trans h'.1 (fun _ x => x) (fun _ x => x),fun a ha => (h'.2 a ha).trans (h.2 a ha)⟩
theorem S54Keep.of_eq {T:Tab} {s t:MachineState} (h:RegsPreserved allClob s t)
    (h':∀ a,t.getMem a=s.getMem a):S54Keep T s t :=
 ⟨h,fun a _ => h' a⟩
theorem S54SubO.not {nds:List (List Node)} {i j a:Nat} (hi:1 ≤ i) (hj:1 ≤ j) (hj':j < 824)
    (ho:S54Own (s54T nds) j a) (h:¬ Sub i j):¬ S54SubO (s54T nds) i a :=
 fun ⟨k,h1,h2,h3⟩ => h (s54T_sep nds k j a (hi.trans h1.geZ) h2 hj hj' h3 ho ▸ h1)
theorem S54NodeL.frameZ {nds:List (List Node)} {s t:MachineState} {i rd:Nat} {es:List PEnt}
    (hi:(s54T nds).Nd i) (hm:∀ a,S54Own (s54T nds) i a -> t.getMem (W64 a)=s.getMem (W64 a))
    (h:S54NodeL (s54T nds) s i rd es):S54NodeL (s54T nds) t i rd es:=by
 have hr:=h.room
 have hhi:i < 824:=hi.2
 have he:∀ j < es.length,∀ z < 24,
     t.getMem (W64 ((s54T nds).eb i+24*j+z)) =
     s.getMem (W64 ((s54T nds).eb i+24*j+z)):=fun j hj z hz =>
  hm _ (Or.inr ⟨hi,Or.inl ⟨by om,by omega⟩⟩)
 have hl:∀ j < es.length,Sr.lw t ((s54T nds).eb i) j=Sr.lw s ((s54T nds).eb i) j :=
  fun j hj => by unfold Sr.lw;rw [he j hj 16 (by om)]
 have hf:∀ f,∀ j < es.length,Sr.fld f t ((s54T nds).eb i) j=Sr.fld f s ((s54T nds).eb i) j :=
  fun f j hj => by unfold Sr.fld;rw [hl j hj]
 have hm_le:=(s54_mod_ok nds hi).2.1
 refine ⟨(hm _ (Or.inl ⟨le_rfl,by omega⟩)).trans h.cnt,hr,h.le,fun j hj => ?_,
  fun j hj h' => (hf _ j hj).trans (h.nx j hj h'),fun j hj => ?_,?_⟩
 · obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩:=h.ents j hj
   exact ⟨⟨(he j hj 0 (by om)).trans h1,(he j hj 8 (by om)).trans h2,h3⟩,by rw [hl j hj];exact h4,h5⟩
 · rw [hf _ j hj];exact h.us j hj
 · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by om)) (fun x hx => ?_)
    (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
   exact hm _ (Or.inr ⟨hi,Or.inr (.inl ⟨by om,by change _ < _+8*s54Alloc i;have:x < s54Alloc i:=Nat.lt_of_lt_of_le hx hm_le;omega⟩)⟩)
theorem S54NodeL.frameW {nds:List (List Node)} {s t:MachineState} {i rd:Nat} {es:List PEnt}
    (hi:(s54T nds).Nd i)
    (hm:∀ a,S54Own (s54T nds) i a -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+32) ->
     t.getMem (W64 a)=s.getMem (W64 a))
    (h:S54NodeL (s54T nds) s i rd es):S54NodeL (s54T nds) t i rd es:=by
 have hr:=h.room
 have hhi:i < 824:=hi.2
 have he:∀ j < es.length,∀ z < 24,
     t.getMem (W64 ((s54T nds).eb i+24*j+z)) =
     s.getMem (W64 ((s54T nds).eb i+24*j+z)):=fun j hj z hz =>
  hm _ (Or.inr ⟨hi,Or.inl ⟨by om,by omega⟩⟩) (by have:=s54_eb_ok nds hi;simp only [Tab.sa,S54_ENT_HI] at *;om)
 have hl:∀ j < es.length,Sr.lw t ((s54T nds).eb i) j=Sr.lw s ((s54T nds).eb i) j :=
  fun j hj => by unfold Sr.lw;rw [he j hj 16 (by om)]
 have hf:∀ f,∀ j < es.length,Sr.fld f t ((s54T nds).eb i) j=Sr.fld f s ((s54T nds).eb i) j :=
  fun f j hj => by unfold Sr.fld;rw [hl j hj]
 have hm_le:=(s54_mod_ok nds hi).2.1
 refine ⟨(hm _ (Or.inl ⟨le_rfl,by omega⟩) (by om)).trans h.cnt,hr,h.le,fun j hj => ?_,
  fun j hj h' => (hf _ j hj).trans (h.nx j hj h'),fun j hj => ?_,?_⟩
 · obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩:=h.ents j hj
   exact ⟨⟨(he j hj 0 (by om)).trans h1,(he j hj 8 (by om)).trans h2,h3⟩,by rw [hl j hj];exact h4,h5⟩
 · rw [hf _ j hj];exact h.us j hj
 · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by om)) (fun x hx => ?_)
    (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
   exact hm _ (Or.inr ⟨hi,Or.inr (.inl ⟨by om,by change _ < _+8*s54Alloc i;have:x < s54Alloc i:=Nat.lt_of_lt_of_le hx hm_le;omega⟩)⟩)
    (by have:=s54_lb_ok nds hi;simp only [Tab.sa,S54_TAB_LO] at *;om)
theorem S54LazyAt.nodeZ {T:Tab} {s:MachineState} {t:Tr} {i rd:Nat} {st:PSt}
    (h:S54LazyAt T s t i rd st) (hi:i ≠ 1):S54NodeL T s i rd st.es:=by
 cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi
theorem S54LazyAt.frameZ {nds:List (List Node)} {c:Ctx} {s u:MachineState} :
    ∀ {t:Tr} {i rd k x:Nat} {st:PSt},Fits (s54T nds) c t i k x -> 1 ≤ i ->
     (∀ j,Sub i j -> j < 824 -> ∀ a,S54Own (s54T nds) j a ->
      u.getMem (W64 a)=s.getMem (W64 a)) ->
     S54LazyAt (s54T nds) s t i rd st -> S54LazyAt (s54T nds) u t i rd st
 | .tip r,i,rd,k,x,.tip es,hF,_,hm,⟨h1,h2,h3⟩ => by
  have:=hF.1;have:=hF.2.1
  exact ⟨h1.frameZ ⟨by change 412 ≤ i at *;om,hF.2.1⟩ (hm i (Sub.reflZ i) hF.2.1),h2,h3⟩
 | .join b n tl tr,i,rd,k,x,.join es l r st q,hF,hi,hm,⟨h1,h2,h3,h4,h5,h6,h7⟩ => by
  obtain ⟨_,f2,_,_,_,f6,f7⟩:=hF
  change i < 412 at f2
  have htip0:(s54T nds).tip0=412:=rfl
  have g:=hm i (Sub.reflZ i) (by om)
  have n6:=h6.nodeZ (by om)
  have n7:=h7.nodeZ (by om)
  refine ⟨fun h => (h1 h).frameZ ⟨by om,by omega⟩ g,(g _ (Or.inl ⟨by om,by omega⟩)).trans h2,
   h3.frameZ h5 (fun _ _ _ => g _ (Or.inl ⟨by om,by omega⟩)) ?_ ?_,h4,h5,
   S54LazyAt.frameZ f6 (by om) (fun j hj => hm j (Sub.upZ (e:=0) (by om) hj)) h6,
   S54LazyAt.frameZ f7 (by om) (fun j hj => hm j (Sub.upZ (e:=1) (by om) hj)) h7⟩
  · exact fun j hj => hm (2*i) (Sub.upZ (e:=0) (by om) (Sub.reflZ _)) (by om) _
     (Or.inr ⟨⟨by om,by omega⟩,Or.inl ⟨by om,by have:=n6.room;omega⟩⟩)
  · exact fun j hj => hm (2*i+1) (Sub.upZ (e:=1) (by om) (Sub.reflZ _)) (by om) _
     (Or.inr ⟨⟨by om,by omega⟩,Or.inl ⟨by om,by have:=n7.room;omega⟩⟩)
 | .tip _,_,_,_,_,.join ..,_,_,_,h => h.elim
 | .join ..,_,_,_,_,.tip _,_,_,_,h => h.elim
theorem s54_lazy_push {nds:List (List Node)} {c:Ctx} {u v:MachineState}
    {t:Tr} {i k x:Nat} {st0:PSt} {e:PEnt}
    (hF:Fits (s54T nds) c t i k x) (hi:2 ≤ i)
    (h:S54LazyAt (s54T nds) u t i st0.es.length st0) (he:Z.EOk e st0)
    (hc:st0.es.length < t.cap) (hN:S54NodeL (s54T nds) v i (st0.es.length+1) (st0.es ++ [e]))
    (hw:∀ a,Tab.sa i+8 ≤ a -> a < Tab.sa i+32 -> v.getMem (W64 a)=u.getMem (W64 a))
    (hm:∀ j,Sub i j -> j ≠ i -> j < 824 -> ∀ a,S54Own (s54T nds) j a ->
     v.getMem (W64 a)=u.getMem (W64 a)) :
    S54LazyAt (s54T nds) v t i (st0.es.length+1) (Z.push e st0):=by
 cases t with
 | tip r =>
  cases st0 with
  | join => exact h.elim
  | tip es =>
   refine ⟨hN,by simpa [PSt.es,Tr.cap] using hc,fun y hy => ?_⟩
   rcases List.mem_append.mp hy with hy | hy
   · exact h.2.2 y hy
   · rw [List.mem_singleton.mp hy];exact he
 | join β n tl tr =>
  cases st0 with
  | tip => exact h.elim
  | join es l r st q =>
   obtain ⟨_,h2,h3,h4,h5,h6,h7⟩:=h
   obtain ⟨_,f2,_,_,_,f6,f7⟩:=hF
   have sl:∀ j,Sub (2*i) j -> Sub i j /\ j ≠ i:=fun j hj => ⟨Sub.upZ (e:=0) (by om) hj,by have:=hj.geZ;omega⟩
   have sr:∀ j,Sub (2*i+1) j -> Sub i j /\ j ≠ i:=fun j hj => ⟨Sub.upZ (e:=1) (by om) hj,by have:=hj.geZ;omega⟩
   have n6:=h6.nodeZ (by om)
   have n7:=h7.nodeZ (by om)
   refine ⟨fun _ => hN,(hw _ (by om) (by om)).trans h2,h3.frameZ h5 hw ?_ ?_,fun y hy => ?_,h5,?_,?_⟩
   · exact fun j hj => hm (2*i) (sl _ (Sub.reflZ _)).1 (by om) f6.ltZ _
      (Or.inr ⟨⟨by om,f6.ltZ⟩,Or.inl ⟨by om,by have:=n6.room;omega⟩⟩)
   · exact fun j hj => hm (2*i+1) (sr _ (Sub.reflZ _)).1 (by om) f7.ltZ _
      (Or.inr ⟨⟨by om,f7.ltZ⟩,Or.inl ⟨by om,by have:=n7.room;omega⟩⟩)
   · rcases List.mem_append.mp hy with hy | hy
     · exact h4 y hy
     · rw [List.mem_singleton.mp hy];exact he
   · exact S54LazyAt.frameZ f6 (by om) (fun j hj => hm j (sl j hj).1 (sl j hj).2) h6
   · exact S54LazyAt.frameZ f7 (by om) (fun j hj => hm j (sr j hj).1 (sr j hj).2) h7
theorem s54_cap_room {nds:List (List Node)} {c:Ctx} {t:Tr} {i k x:Nat}
    (hF:Fits (s54T nds) c t i k x) (hi:2 ≤ i):t.cap ≤ (s54T nds).room i:=by
 cases t with
 | tip r => rw [Tab.room,if_neg (Nat.not_lt_of_ge hF.1)];exact hF.2.2.1.le
 | join β n l r => rw [Tab.room,if_pos hF.2.1];have:n=(s54T nds).cap i:=(hF.2.2.1 (by om)).1;simp only [Tr.cap];om
theorem S54NodeD.frame {nds:List (List Node)} {s u:MachineState} {i rd nF:Nat}
    {es:List PEnt} {us:List Nat} (hi:(s54T nds).Nd i)
    (hm:∀ a,S54Own (s54T nds) i a -> u.getMem (W64 a)=s.getMem (W64 a))
    (h:S54NodeD (s54T nds) s i rd es nF us):S54NodeD (s54T nds) u i rd es nF us:=by
 have hr:=h.room
 have hmod:=(s54_mod_ok nds hi).2.1
 have he:∀ j < es.length,∀ z < 24,
     u.getMem (W64 ((s54T nds).eb i+24*j+z)) =
     s.getMem (W64 ((s54T nds).eb i+24*j+z)):=fun j hj z hz =>
  hm _ (Or.inr ⟨hi,Or.inl ⟨by om,by omega⟩⟩)
 have hb:∀ x < (s54T nds).bt i,
     u.getMem (W64 ((s54T nds).ub i+8*x)) =
     s.getMem (W64 ((s54T nds).ub i+8*x)):=fun x hx =>
  hm _ (Or.inr ⟨hi,Or.inr (.inr ⟨by om,by change _ < _+8*s54Alloc i;have:x < s54Alloc i:=Nat.lt_of_lt_of_le hx hmod;omega⟩)⟩)
 have hb':∀ x < (s54T nds).bt i,
     u.getMem (W64 ((s54T nds).lb i+8*x)) =
     s.getMem (W64 ((s54T nds).lb i+8*x)):=fun x hx =>
  hm _ (Or.inr ⟨hi,Or.inr (.inl ⟨by om,by change _ < _+8*s54Alloc i;have:x < s54Alloc i:=Nat.lt_of_lt_of_le hx hmod;omega⟩)⟩)
 have hc:∀ f (l:List Nat),(∀ j ∈ l,j < es.length) -> Chain f s ((s54T nds).eb i) l ->
     Chain f u ((s54T nds).eb i) l:=fun f => Chain.frameZ fun j hj => he j hj 16 (by om)
 refine ⟨(hm _ (Or.inl ⟨le_rfl,by omega⟩)).trans h.cnt,
  (hm _ (Or.inl ⟨by om,by omega⟩)).trans h.full,hr,h.rdl,h.le,
  Wk.ents_frame he h.ents,h.lt,h.nodup,?_,fun h4 j hj hr' => ?_,fun h4 x hx => ?_⟩
 · have hu:=h.use
   unfold S54UseB at hu ⊢
   split_ifs at hu ⊢
   · have hb0:=hb 0 (s54_mod_ok nds hi).1
     exact ⟨hb0.trans hu.1,hc _ _ h.lt hu.2⟩
   · exact fun x hx => ⟨(hb x hx).trans (hu x hx).1,
      hc _ _ (fun j hj => h.lt j (List.mem_of_mem_filter hj)) (hu x hx).2⟩
 · have:=h.nx h4 j hj hr'
   unfold Sr.fld Sr.lw at this ⊢;rw [he j hj 16 (by om)];exact this
 · refine ⟨(hb' x hx).trans (h.bk h4 x hx).1,hc _ _ (fun j hj => ?_) (h.bk h4 x hx).2⟩
   have:=List.mem_range.mp (List.mem_of_mem_filter hj)
   have:=h.rdl;have:=h.le;om
theorem s54_fld_keep {s u:MachineState} {lb eb m rd:Nat} {es es':List PEnt}
    (h:S54Bkts 32 s lb eb m es (List.range rd)) (h':S54Bkts 32 u lb eb m es' (List.range rd))
    (hp:es <+: es') (hr:rd ≤ es.length) (hm:0 < m) :
    ∀ j < rd,fld 32 u eb j=fld 32 s eb j:=fun j hj => by
 have hx:(es.getD j default).v.toNat % m < m:=Nat.mod_lt _ hm
 have e:inResidue m es' (List.range rd)=inResidue m es (List.range rd):=funext fun x =>
  List.filter_congr fun a ha => by
   have ha:=List.mem_range.1 ha
   obtain ⟨z,rfl⟩:=hp
   rw [List.getD_append _ _ _ _ (by om)]
 have h2:=(h' _ hx).2
 rw [e] at h2
 exact Wk.chain_fld (h _ hx).2 h2 j (List.mem_filter.2 ⟨List.mem_range.2 hj,by simp⟩)
def S54AtE:PSt -> Nat -> Nat -> List PEnt -> Prop
 | .tip es,i,j,es' => j=i /\ es'=es
 | .join es l r _ _,i,j,es' => (j=i /\ es'=es) \/ S54AtE l (2*i) j es' \/ S54AtE r (2*i+1) j es'
theorem S54AtE.nd {T:Tab} {c:Ctx} {s:MachineState} :
    ∀ {t:Tr} {i rd k x j:Nat} {st:PSt} {es:List PEnt},
     Fits T c t i k x -> S54LazyAt T s t i rd st -> S54AtE st i j es -> i ≤ j /\ j < 2*T.tip0 /\ Sub i j
 | .tip _,_,_,_,_,j,.tip _,_,hF,_,⟨rfl,_⟩ => ⟨le_rfl,hF.2.1,Sub.reflZ _⟩
 | .join ..,i,_,_,_,j,.join _ l r _ _,_,hF,hla,h => by
  rcases h with ⟨rfl,_⟩ | hl | hr
  · exact ⟨le_rfl,by have:=hF.2.1;om,Sub.reflZ _⟩
  · obtain ⟨a,b,c⟩:=S54AtE.nd hF.2.2.2.2.2.1 hla.2.2.2.2.2.1 hl
    exact ⟨by om,b,Sub.upZ (e:=0) (by om) c⟩
  · obtain ⟨a,b,c⟩:=S54AtE.nd hF.2.2.2.2.2.2 hla.2.2.2.2.2.2 hr
    exact ⟨by om,b,Sub.upZ (e:=1) (by om) c⟩
 | .tip _,_,_,_,_,_,.join ..,_,_,hla,_ => hla.elim
 | .join ..,_,_,_,_,_,.tip _,_,_,hla,_ => hla.elim
private theorem s54_sub_kid {i j:Nat} (h:Sub i j) (hlt:i < j):Sub (2*i) j \/ Sub (2*i+1) j:=by
 obtain ⟨k,rfl⟩:=h
 cases k with
 | zero => simp at hlt
 | succ k =>
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h0 | h1
  · left;exact ⟨k,by omega⟩
  · right;exact ⟨k,by omega⟩
theorem S54AtE.nd' {T:Tab} {c:Ctx} :
    ∀ {t:Tr} {i k x j:Nat} {st:PSt} {es:List PEnt},
     Fits T c t i k x -> Wf t st -> S54AtE st i j es -> i ≤ j /\ j < 2*T.tip0 /\ Sub i j
 | .tip _,_,_,_,j,.tip _,_,hF,_,⟨rfl,_⟩ => ⟨le_rfl,hF.2.1,Sub.reflZ _⟩
 | .join ..,i,_,_,j,.join _ l r _ _,_,hF,hwf,h => by
  rcases h with ⟨rfl,_⟩ | hl | hr
  · exact ⟨le_rfl,by have:=hF.2.1;om,Sub.reflZ _⟩
  · obtain ⟨a,b,c⟩:=S54AtE.nd' hF.2.2.2.2.2.1 hwf.2.2.1 hl
    exact ⟨by om,b,Sub.upZ (e:=0) (by om) c⟩
  · obtain ⟨a,b,c⟩:=S54AtE.nd' hF.2.2.2.2.2.2 hwf.2.2.2 hr
    exact ⟨by om,b,Sub.upZ (e:=1) (by om) c⟩
 | .tip _,_,_,_,_,.join ..,_,_,hwf,_ => hwf.elim
 | .join ..,_,_,_,_,.tip _,_,_,hwf,_ => hwf.elim
theorem S54AtE.ex {T:Tab} {c:Ctx} {s:MachineState} :
    ∀ {t:Tr} {i rd k x j:Nat} {st:PSt},
     Fits T c t i k x -> S54LazyAt T s t i rd st -> Sub i j -> j < 2*T.tip0 -> ∃ es,S54AtE st i j es
 | .tip _,i,_,_,_,j,.tip es,hF,_,hij,hj => by
  obtain ⟨m,hm⟩:=hij
  have:j=i:=by
   cases m with
   | zero => simpa using hm
   | succ m =>
    have h1:2 ≤ 2 ^ (m+1):=by have:=Nat.one_le_two_pow (n:=m);om
    have h2:j / 2 ^ (m+1) ≤ j / 2:=Nat.div_le_div_left h1 (by dc)
    have:=hF.1;om
  subst this;exact ⟨es,rfl,rfl⟩
 | .join ..,i,_,_,_,j,.join es l r _ _,hF,hla,hij,hj => by
  by_cases hji:j=i
  · subst hji;exact ⟨es,.inl ⟨rfl,rfl⟩⟩
  · rcases s54_sub_kid hij (by have:=hij.geZ;om) with hl | hr
    · obtain ⟨es',hes⟩:=S54AtE.ex hF.2.2.2.2.2.1 hla.2.2.2.2.2.1 hl hj
      exact ⟨es',.inr (.inl hes)⟩
    · obtain ⟨es',hes⟩:=S54AtE.ex hF.2.2.2.2.2.2 hla.2.2.2.2.2.2 hr hj
      exact ⟨es',.inr (.inr hes)⟩
 | .tip _,_,_,_,_,_,.join ..,_,hla,_,_ => hla.elim
 | .join ..,_,_,_,_,_,.tip _,_,hla,_,_ => hla.elim
theorem S54LazyAt.node {T:Tab} {s:MachineState} :
    ∀ {t:Tr} {i rd j:Nat} {st:PSt} {es:List PEnt},
     1 ≤ i -> S54LazyAt T s t i rd st -> S54AtE st i j es -> 2 ≤ j -> ∃ rd',S54NodeL T s j rd' es
 | .tip _,i,rd,j,.tip es,es',hi,hla,h,hj2 => by
  obtain ⟨rfl,rfl⟩:=h;exact ⟨rd,hla.1⟩
 | .join ..,i,rd,j,.join es l r _ _,es',hi,hla,h,hj2 => by
  rcases h with ⟨rfl,rfl⟩ | hl | hr
  · exact ⟨rd,hla.1 (by om)⟩
  · exact S54LazyAt.node (by om) hla.2.2.2.2.2.1 hl hj2
  · exact S54LazyAt.node (by om) hla.2.2.2.2.2.2 hr hj2
 | .tip _,_,_,_,.join ..,_,_,hla,_,_ => hla.elim
 | .join ..,_,_,_,.tip _,_,_,hla,_,_ => hla.elim
theorem S54LazyAt.ent {T:Tab} {s:MachineState} :
    ∀ {t:Tr} {i rd:Nat} {st:PSt},
     2 ≤ i -> S54LazyAt T s t i rd st -> EntT T s i st
 | .tip _,i,_,.tip es,hi,hla => ⟨hla.1.ents,hla.1.room⟩
 | .join ..,i,_,.join es l r _ _,hi,hla =>
  ⟨fun _ => ⟨(hla.1 (by om)).ents,(hla.1 (by om)).room⟩,
   S54LazyAt.ent (by om) hla.2.2.2.2.2.1,S54LazyAt.ent (by om) hla.2.2.2.2.2.2⟩
 | .tip _,_,_,.join ..,_,hla => hla.elim
 | .join ..,_,_,.tip _,_,hla => hla.elim
private theorem s54_or48_fields (w:Word) (hus:w.toNat / 2 ^ 48 % 2 ^ 16=0 \/ w.toNat / 2 ^ 48 % 2 ^ 16=1) :
    (w ||| 1#64 <<< 48).toNat % 2 ^ 32=w.toNat % 2 ^ 32 /\
    (w ||| 1#64 <<< 48).toNat / 2 ^ 32 % 2 ^ 16=w.toNat / 2 ^ 32 % 2 ^ 16 /\
    (w ||| 1#64 <<< 48).toNat / 2 ^ 48 % 2 ^ 16=1:=by
 have ht:(1#64 <<< 48:Word).toNat=2 ^ 48:=rfl
 have h48:(w ||| 1#64 <<< 48).toNat=w.toNat ||| 2 ^ 48:=by rw [BitVec.toNat_or,ht]
 have hlt:=w.isLt
 have hlt':(w.toNat ||| 2 ^ 48) < 2 ^ 64:=by rw [← h48];exact BitVec.isLt _
 have hlo:(w.toNat ||| 2 ^ 48) % 2 ^ 48=w.toNat % 2 ^ 48:=by
  apply Nat.eq_of_testBit_eq;intro k
  by_cases hk:k < 48
  · simp only [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,
     Nat.testBit_or,Nat.testBit_two_pow,decide_eq_false (by om:¬ 48=k),Bool.or_false]
  · simp only [Nat.testBit_mod_two_pow,decide_eq_false hk,Bool.false_and]
 have htop:(w.toNat ||| 2 ^ 48) / 2 ^ 48=(w.toNat / 2 ^ 48) ||| 1:=by
  apply Nat.eq_of_testBit_eq;intro k
  rw [Nat.testBit_or,Nat.testBit_div_two_pow,Nat.testBit_or,Nat.testBit_div_two_pow,
   Nat.testBit_two_pow]
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
   have hk1:Nat.testBit 1 (k+1)=false :=
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
   have hne:(48=k+1+48) <-> False:=⟨fun h => by om,False.elim⟩
   simp [hk1,hne]
 have hhi16:(w.toNat ||| 2 ^ 48) / 2 ^ 48 % 2 ^ 16=1:=by
  rw [htop]
  have hm:((w.toNat / 2 ^ 48) ||| 1) % 2 ^ 16=((w.toNat / 2 ^ 48 % 2 ^ 16) ||| 1):=by
   apply Nat.eq_of_testBit_eq;intro k
   by_cases hk:k < 16
   · simp only [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_or]
   · simp only [Nat.testBit_mod_two_pow,decide_eq_false hk,Bool.false_and]
     have hl:(w.toNat / 2 ^ 48 % 2 ^ 16 ||| 1) < 2 ^ 16:=by
      rcases hus with h | h <;> rw [h] <;> dc
     exact (Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_right (by dc) (by om)))).symm
  rw [hm]
  rcases hus with h | h <;> rw [h] <;> dc
 refine ⟨?_,?_,hhi16⟩
 · rw [h48,show (w.toNat ||| 2 ^ 48) % 2 ^ 32=(w.toNat ||| 2 ^ 48) % 2 ^ 48 % 2 ^ 32 by om,hlo];om
 · rw [h48,show (w.toNat ||| 2 ^ 48) / 2 ^ 32 % 2 ^ 16=(w.toNat ||| 2 ^ 48) % 2 ^ 48 / 2 ^ 32 by om,hlo];om
private theorem s54_chain32_frame {eb:Nat} {s u:MachineState} :
    ∀ {l:List Nat},(∀ y ∈ l,fld 32 u eb y=fld 32 s eb y) -> Chain 32 s eb l -> Chain 32 u eb l
 | [],_,_ => trivial
 | y :: l,hf,⟨h1,h2⟩ =>
  ⟨(hf y List.mem_cons_self).trans h1,
   s54_chain32_frame (fun k hk => hf k (List.mem_cons_of_mem _ hk)) h2⟩
private theorem S54AtE.self (st:PSt) (i:Nat):S54AtE st i i st.es:=by
 cases st <;> [exact ⟨rfl,rfl⟩;exact .inl ⟨rfl,rfl⟩]
theorem S54LazyAt.mark {nds:List (List Node)} {s u:MachineState} :
    ∀ {t:Tr} {i rd:Nat} {st:PSt},
     1 ≤ i -> (∀ r,t=.tip r -> 2 ≤ i) -> S54LazyAt (s54T nds) s t i rd st ->
     (∀ j es,S54AtE st i j es ->
      (∀ z < 32,u.getMem (W64 (Tab.sa j+z))=s.getMem (W64 (Tab.sa j+z))) /\
      (2 ≤ j -> (∀ y < es.length,
          u.getMem (W64 ((s54T nds).eb j+24*y))=s.getMem (W64 ((s54T nds).eb j+24*y)) /\
          u.getMem (W64 ((s54T nds).eb j+24*y+8))=s.getMem (W64 ((s54T nds).eb j+24*y+8)) /\
          (u.getMem (W64 ((s54T nds).eb j+24*y+16))=s.getMem (W64 ((s54T nds).eb j+24*y+16)) \/
           u.getMem (W64 ((s54T nds).eb j+24*y+16))=s.getMem (W64 ((s54T nds).eb j+24*y+16)) ||| (1#64 <<< 48) /\ Twin es y)) /\
       (∀ y < (s54T nds).bt j,u.getMem (W64 ((s54T nds).lb j+8*y))=s.getMem (W64 ((s54T nds).lb j+8*y))))) ->
     S54LazyAt (s54T nds) u t i rd st
 | .tip r,i,rd,.tip es,_,htip,hla,hm => by
  have hi2:2 ≤ i:=htip r rfl
  obtain ⟨N,h2,h3⟩:=hla
  obtain ⟨hsa,hrest⟩:=hm i es ⟨rfl,rfl⟩
  obtain ⟨heb,hlb⟩:=hrest hi2
  have f32:∀ y < es.length,Sr.fld 32 u ((s54T nds).eb i) y=Sr.fld 32 s ((s54T nds).eb i) y:=fun y hy => by
   rcases (heb y hy).2.2 with h | ⟨h,_⟩
   · unfold Sr.fld Sr.lw;rw [h]
   · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
         (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
      rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
     unfold Sr.fld Sr.lw;rw [h];exact (s54_or48_fields _ hus).2.1
  refine ⟨⟨(hsa 0 (by dc)).trans N.cnt,N.room,N.le,fun y hy => ?_,
   fun y hy h' => (f32 y hy).trans (N.nx y hy h'),fun y hy => ?_,fun x hx => ?_⟩,h2,h3⟩
  · obtain ⟨⟨a0,a1,a2⟩,a3,a4⟩:=N.ents y hy
    rcases (heb y hy).2.2 with h | ⟨h,_⟩
    · exact ⟨⟨(heb y hy).1.trans a0,(heb y hy).2.1.trans a1,a2⟩,by unfold Sr.lw;rw [h];exact a3,a4⟩
    · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
          (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
       rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
      exact ⟨⟨(heb y hy).1.trans a0,(heb y hy).2.1.trans a1,a2⟩,by unfold Sr.lw;rw [h];exact (s54_or48_fields _ hus).1.trans a3,a4⟩
  · rcases (heb y hy).2.2 with h | ⟨h,htw⟩
    · unfold Sr.fld Sr.lw at *;rw [h];exact N.us y hy
    · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
          (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
       rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
      right;exact ⟨by unfold Sr.fld Sr.lw;rw [h];exact (s54_or48_fields _ hus).2.2,htw⟩
  · obtain ⟨b1,b2⟩:=N.bk x hx
    exact ⟨(hlb x hx).trans b1,s54_chain32_frame (fun y hy => f32 y ((List.mem_range.mp (List.mem_of_mem_filter hy)).trans_le N.le)) b2⟩
 | .join β n tl tr,i,rd,.join es l r st q,hi,_,hla,hm => by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hla
  obtain ⟨hsa,hrest⟩:=hm i es (.inl ⟨rfl,rfl⟩)
  have kid_f32:∀ (c:Nat) (st':PSt) (t':Tr),
      S54LazyAt (s54T nds) s t' c (if c=2*i then min ((st+1) / 2) l.es.length else min (st / 2) r.es.length) st' ->
      2 ≤ c -> (∀ y < st'.es.length,
       u.getMem (W64 ((s54T nds).eb c+24*y))=s.getMem (W64 ((s54T nds).eb c+24*y)) /\
       u.getMem (W64 ((s54T nds).eb c+24*y+8))=s.getMem (W64 ((s54T nds).eb c+24*y+8)) /\
       (u.getMem (W64 ((s54T nds).eb c+24*y+16))=s.getMem (W64 ((s54T nds).eb c+24*y+16)) \/
        u.getMem (W64 ((s54T nds).eb c+24*y+16))=s.getMem (W64 ((s54T nds).eb c+24*y+16)) ||| (1#64 <<< 48) /\ Twin st'.es y)) ->
      ∀ y < st'.es.length,Sr.fld 32 u ((s54T nds).eb c) y=Sr.fld 32 s ((s54T nds).eb c) y:=by
   intro c st' t' lac hc heb y hy
   have Nc:=lac.nodeZ (by om)
   rcases (heb y hy).2.2 with h | ⟨h,_⟩
   · unfold Sr.fld Sr.lw;rw [h]
   · have hus:(s.getMem (W64 ((s54T nds).eb c+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
         (s.getMem (W64 ((s54T nds).eb c+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
      rcases Nc.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
     unfold Sr.fld Sr.lw;rw [h];exact (s54_or48_fields _ hus).2.1
  have hwait:WaitAt (s54T nds) u i st q:=by
   obtain ⟨e0,ps,hqw,w1,w2,w3⟩:=h3
   refine ⟨e0,ps,hqw,(hsa 16 (by dc)).trans w1,(hsa 24 (by dc)).trans w2,?_⟩
   rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
   · rw [h0] at w3 ⊢
     have hc6:=(hm (2*i) l.es (.inr (.inl (S54AtE.self l (2*i))))).2 (by om) |>.1
     have hf6:=kid_f32 (2*i) l tl (by simpa using h6) (by om) hc6
     exact s54_chain32_frame (fun y hy => hf6 y (by
      exact (h5 (y,e0) (by rw [hqw];exact List.mem_map.mpr ⟨y,hy,by simp [h0]⟩)).1)) w3
   · rw [h0] at w3 ⊢
     have hc7:=(hm (2*i+1) r.es (.inr (.inr (S54AtE.self r (2*i+1))))).2 (by om) |>.1
     have hf7:=kid_f32 (2*i+1) r tr (by simpa [show ¬ 2*i+1=2*i by om] using h7) (by om) hc7
     exact s54_chain32_frame (fun y hy => hf7 y (by
      exact (h5 (e0,y) (by rw [hqw];exact List.mem_map.mpr ⟨y,hy,by simp [h0]⟩)).2)) w3
  refine ⟨fun hi1 => ?_,(hsa 8 (by dc)).trans h2,hwait,h4,h5,
   S54LazyAt.mark (by om) (fun _ _ => by om) h6 (fun j es' hj => hm j es' (.inr (.inl hj))),
   S54LazyAt.mark (by om) (fun _ _ => by om) h7 (fun j es' hj => hm j es' (.inr (.inr hj)))⟩
  have N:=h1 hi1
  have hi2:2 ≤ i:=by om
  obtain ⟨heb,hlb⟩:=hrest hi2
  have f32:∀ y < es.length,Sr.fld 32 u ((s54T nds).eb i) y=Sr.fld 32 s ((s54T nds).eb i) y:=fun y hy => by
   rcases (heb y hy).2.2 with h | ⟨h,_⟩
   · unfold Sr.fld Sr.lw;rw [h]
   · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
         (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
      rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
     unfold Sr.fld Sr.lw;rw [h];exact (s54_or48_fields _ hus).2.1
  refine ⟨(hsa 0 (by dc)).trans N.cnt,N.room,N.le,fun y hy => ?_,
   fun y hy h' => (f32 y hy).trans (N.nx y hy h'),fun y hy => ?_,fun x hx => ?_⟩
  · obtain ⟨⟨a0,a1,a2⟩,a3,a4⟩:=N.ents y hy
    rcases (heb y hy).2.2 with h | ⟨h,_⟩
    · exact ⟨⟨(heb y hy).1.trans a0,(heb y hy).2.1.trans a1,a2⟩,by unfold Sr.lw;rw [h];exact a3,a4⟩
    · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
          (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
       rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
      exact ⟨⟨(heb y hy).1.trans a0,(heb y hy).2.1.trans a1,a2⟩,by unfold Sr.lw;rw [h];exact (s54_or48_fields _ hus).1.trans a3,a4⟩
  · rcases (heb y hy).2.2 with h | ⟨h,htw⟩
    · unfold Sr.fld Sr.lw at *;rw [h];exact N.us y hy
    · have hus:(s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=0 \/
          (s.getMem (W64 ((s54T nds).eb i+24*y+16))).toNat / 2 ^ 48 % 2 ^ 16=1:=by
       rcases N.us y hy with hu | ⟨hu,_⟩ <;> [left;right] <;> exact hu
      right;exact ⟨by unfold Sr.fld Sr.lw;rw [h];exact (s54_or48_fields _ hus).2.2,htw⟩
  · obtain ⟨b1,b2⟩:=N.bk x hx
    exact ⟨(hlb x hx).trans b1,s54_chain32_frame (fun y hy => f32 y ((List.mem_range.mp (List.mem_of_mem_filter hy)).trans_le N.le)) b2⟩
 | .tip _,_,_,.join ..,_,_,hla,_ => hla.elim
 | .join ..,_,_,.tip _,_,_,hla,_ => hla.elim
private theorem s54_lazy_init_aux {nds:List (List Node)} {s:MachineState}
    (hz:∀ a:Word,0x110000 ≤ a.toNat -> a.toNat < S54_TAB_HI -> s.getMem a=0#64) :
    ∀ (t:Tr) (i x:Nat),1 ≤ i -> i < 824 -> (∀ r,t=.tip r -> 2 ≤ i) ->
     Fits (s54T nds) (htCtx 3 0 nds) t i (htHeight 3 - i.log2) x ->
     S54LazyAt (s54T nds) s t i 0 (PSt.init t)
 | .tip r,i,x,h1,hi2,htip,hF => by
  have hi:2 ≤ i:=htip r rfl
  have nd:(s54T nds).Nd i:=⟨hi,hi2⟩
  have hm:=s54_mod_ok nds nd
  have hl:=s54_lb_ok nds nd
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  have htip0:(s54T nds).tip0=412:=rfl
  have hsa_ok:∀ off,off < 32 -> 0x110000 ≤ (W64 (Tab.sa i+off)).toNat /\
      (W64 (Tab.sa i+off)).toNat < S54_TAB_HI:=fun off hoff => by
   simp only [Tab.sa,S54_TAB_HI] at *;rw [BVN (by om)];om
  refine ⟨⟨hz _ (hsa_ok 0 (by dc)).1 (hsa_ok 0 (by dc)).2,
   by simp [PSt.init],le_rfl,fun j hj => by simp [PSt.init] at hj,
   fun j hj _ => by simp [PSt.init] at hj,fun j hj => by simp [PSt.init] at hj,
   fun z hz' => ?_⟩,Nat.zero_le r,fun _ h => by simp [PSt.init] at h⟩
  have:inResidue ((s54T nds).bt i) [] (List.range 0) z=[]:=by simp [inResidue]
  rw [this]
  have hlt_mem:(s54T nds).lb i+8*z < MEMORY_BYTES:=by
   have hmod:=hm.2.1;change z < s54Mod i at hz';have:z < s54Alloc i:=Nat.lt_of_lt_of_le hz' hmod
   have:=hl.2.2.2;simp only [S54_TAB_HI] at *;om
  refine ⟨hz _ (by rw [BVN (by om)];have:=hl.2.2.1;simp only [S54_TAB_LO] at *;om)
   (by rw [BVN (by om)]
       have hmod:=hm.2.1;change z < s54Mod i at hz';have:z < s54Alloc i:=Nat.lt_of_lt_of_le hz' hmod
       have:=hl.2.2.2;simp only [S54_TAB_HI] at *;om),trivial⟩
 | .join β n tl tr,i,x,h1,hi2,_,hF => by
  obtain ⟨_,f2,_,_,_,fl,fr⟩:=hF
  change i < 412 at f2
  have htl:(∀ r,tl=.tip r -> 2 ≤ 2*i):=fun _ _ => by om
  have htr:(∀ r,tr=.tip r -> 2 ≤ 2*i+1):=fun _ _ => by om
  have hlog0:(2*i).log2=i.log2+1:=Wk.log2_kid (e:=0) h1 (by dc)
  have hlog1:(2*i+1).log2=i.log2+1:=Wk.log2_kid (e:=1) h1 (by dc)
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  have hsa_ok:∀ off,off < 32 -> 0x110000 ≤ (W64 (Tab.sa i+off)).toNat /\
      (W64 (Tab.sa i+off)).toNat < S54_TAB_HI:=fun off hoff => by
   simp only [Tab.sa,S54_TAB_HI] at *;rw [BVN (by om)];om
  refine ⟨fun hi => ?_,hz _ (hsa_ok 8 (by dc)).1 (hsa_ok 8 (by dc)).2,
   ⟨0,[],rfl,hz _ (hsa_ok 16 (by dc)).1 (hsa_ok 16 (by dc)).2,
    hz _ (hsa_ok 24 (by dc)).1 (hsa_ok 24 (by dc)).2,trivial⟩,
   fun _ h => by simp [PSt.init] at h,fun _ h => by simp [PSt.init] at h,?_,?_⟩
  · have nd:(s54T nds).Nd i:=⟨by om,hi2⟩
    have hm:=s54_mod_ok nds nd
    have hl:=s54_lb_ok nds nd
    refine ⟨hz _ (hsa_ok 0 (by dc)).1 (hsa_ok 0 (by dc)).2,
     by simp [PSt.init],le_rfl,fun j hj => by simp [PSt.init] at hj,
     fun j hj _ => by simp [PSt.init] at hj,fun j hj => by simp [PSt.init] at hj,
     fun z hz' => ?_⟩
    have:inResidue ((s54T nds).bt i) [] (List.range 0) z=[]:=by simp [inResidue]
    rw [this]
    have hlt_mem:(s54T nds).lb i+8*z < MEMORY_BYTES:=by
     have hmod:=hm.2.1;change z < s54Mod i at hz';have:z < s54Alloc i:=Nat.lt_of_lt_of_le hz' hmod
     have:=hl.2.2.2;simp only [S54_TAB_HI] at *;om
    refine ⟨hz _ (by rw [BVN (by om)];have:=hl.2.2.1;simp only [S54_TAB_LO] at *;om)
     (by rw [BVN (by om)]
         have hmod:=hm.2.1;change z < s54Mod i at hz';have:z < s54Alloc i:=Nat.lt_of_lt_of_le hz' hmod
         have:=hl.2.2.2;simp only [S54_TAB_HI] at *;om),trivial⟩
  · simp only [PSt.init,PSt.es,List.length_nil,Nat.zero_add,Nat.zero_div,min_self]
    have fl':Fits (s54T nds) (htCtx 3 0 nds) tl (2*i) (htHeight 3 - (2*i).log2) (2*x):=by
     rw [hlog0,show htHeight 3 - (i.log2+1)=(htHeight 3 - i.log2) - 1 by om];exact fl
    exact s54_lazy_init_aux hz tl (2*i) (2*x) (by om)
     (by have:=fl.ltZ;change 2*i < 2*412 at this;om) htl fl'
  · simp only [PSt.init,PSt.es,List.length_nil,Nat.zero_div,min_self]
    have fr':Fits (s54T nds) (htCtx 3 0 nds) tr (2*i+1) (htHeight 3 - (2*i+1).log2) (2*x+1):=by
     rw [hlog1,show htHeight 3 - (i.log2+1)=(htHeight 3 - i.log2) - 1 by om];exact fr
    exact s54_lazy_init_aux hz tr (2*i+1) (2*x+1) (by om)
     (by have:=fr.ltZ;change 2*i+1 < 2*412 at this;om) htr fr'
theorem s54_lazy_init {nds:List (List Node)} {s:MachineState} {β n:Nat} {tl tr:Tr}
    (hz:∀ a:Word,0x110000 ≤ a.toNat -> a.toNat < S54_TAB_HI -> s.getMem a=0#64)
    (hF:Fits (s54T nds) (htCtx 3 0 nds) (.join β n tl tr) 1 (htHeight 3) 0) :
    S54LazyAt (s54T nds) s (.join β n tl tr) 1 0 (PSt.init (.join β n tl tr)) :=
 s54_lazy_init_aux hz (.join β n tl tr) 1 0 le_rfl (by dc) (fun _ h => by cases h) hF
theorem s54_twins_iff:∀ (st:PSt) (i:Nat),
    st.twins=false <-> ∀ j es,S54AtE st i j es -> (es.map PEnt.v).Nodup
 | .tip es,i => by
  simp only [PSt.twins,S54AtE,Bool.not_eq_false',decide_eq_true_eq]
  exact ⟨fun h j es' ⟨rfl,rfl⟩ => h,fun h => h i es ⟨rfl,rfl⟩⟩
 | .join es l r _ _,i => by
  simp only [PSt.twins,Bool.or_eq_false_iff,Bool.not_eq_false',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨he,hl⟩,hr⟩ j es' (⟨rfl,rfl⟩ | h1 | h2)
    · exact he
    · exact (s54_twins_iff l (2*i)).mp hl j es' h1
    · exact (s54_twins_iff r (2*i+1)).mp hr j es' h2
  · intro h
    exact ⟨⟨h i es (.inl ⟨rfl,rfl⟩),
            (s54_twins_iff l (2*i)).mpr fun j es' hj => h j es' (.inr (.inl hj))⟩,
           (s54_twins_iff r (2*i+1)).mpr fun j es' hj => h j es' (.inr (.inr hj))⟩
theorem s54_small_of {nds:List (List Node)} {c:Ctx} :
    ∀ {t:Tr} {i k x:Nat} {st:PSt},
     Fits (s54T nds) c t i k x -> 2 ≤ i -> Even t st ->
     ∀ j es,S54AtE st i j es -> es.length ≤ Top.cc (s54T nds) j
 | .tip r,i,_,_,.tip es,hF,_,hev,j,es',h => by
  obtain ⟨rfl,rfl⟩:=h
  rw [Top.cc,if_neg (Nat.not_lt_of_ge hF.1),← hF.2.2.1];exact hev
 | .join ..,i,_,_,.join es l r _ _,hF,hi,hev,j,es',h => by
  rcases h with ⟨rfl,rfl⟩ | hl | hr
  · rw [Top.cc,if_pos hF.2.1,← (hF.2.2.1 (by om)).1];exact hev.1
  · exact s54_small_of hF.2.2.2.2.2.1 (by om) hev.2.2.2.1 j es' hl
  · exact s54_small_of hF.2.2.2.2.2.2 (by om) hev.2.2.2.2 j es' hr
 | .tip _,_,_,_,.join ..,_,_,hev,_,_,_ => hev.elim
 | .join ..,_,_,_,.tip _,_,_,hev,_,_,_ => hev.elim
def S54Sel:PSt -> Nat -> Nat -> Nat -> Nat -> PEnt -> Prop
 | .tip es,i,x0,j,y,e => j=i /\ y=x0 /\ y < es.length /\ e=es.getD y default
 | .join es l r _ _,i,x0,j,y,e =>
  (j=i /\ y=x0 /\ y < es.length /\ e=es.getD y default) \/
  (x0 < es.length /\ let e0:=es.getD x0 default;
   S54Sel l (2*i) e0.li j y e \/ S54Sel r (2*i+1) e0.ri j y e)
def S54Sel2 (l r:PSt) (x1 x2 j y:Nat) (e:PEnt):Prop :=
 S54Sel l 2 x1 j y e \/ S54Sel r 3 x2 j y e
theorem S54Sel.ex {T:Tab} {c:Ctx} :
    ∀ {t:Tr} {i k x j x0:Nat} {st:PSt},
     Fits T c t i k x -> Wf t st -> Sub i j -> j < 2*T.tip0 -> x0 < st.es.length ->
     ∃ y e,S54Sel st i x0 j y e
 | .tip r,i,_,_,j,x0,.tip es,hF,_,hij,_,hx0 => by
  obtain ⟨m,hm⟩:=hij
  have hji:j=i:=by
   cases m with
   | zero => simpa using hm
   | succ m =>
    have h1:2 ≤ 2 ^ (m+1):=by have:=Nat.one_le_two_pow (n:=m);om
    have h2:j / 2 ^ (m+1) ≤ j / 2:=Nat.div_le_div_left h1 (by dc)
    have:=hF.1;om
  subst hji
  exact ⟨x0,es.getD x0 default,rfl,rfl,hx0,rfl⟩
 | .join ..,i,_,_,j,x0,.join es l r _ _,hF,hwf,hij,hj,hx0 => by
  by_cases hji:j=i
  · subst hji;exact ⟨x0,es.getD x0 default,.inl ⟨rfl,rfl,hx0,rfl⟩⟩
  · have hlir:=hwf.1 (es.getD x0 default) (getD_mem hx0)
    rcases s54_sub_kid hij (by have:=hij.geZ;om) with hl | hr
    · obtain ⟨y,e,hs⟩:=S54Sel.ex hF.2.2.2.2.2.1 hwf.2.2.1 hl hj hlir.2.1
      exact ⟨y,e,.inr ⟨hx0,.inl hs⟩⟩
    · obtain ⟨y,e,hs⟩:=S54Sel.ex hF.2.2.2.2.2.2 hwf.2.2.2 hr hj hlir.2.2
      exact ⟨y,e,.inr ⟨hx0,.inr hs⟩⟩
 | .tip _,_,_,_,_,_,.join ..,_,hwf,_,_,_ => hwf.elim
 | .join ..,_,_,_,_,_,.tip _,_,hwf,_,_,_ => hwf.elim
theorem S54Sel.up:∀ {st:PSt} {i x0 j y:Nat} {e:PEnt},
    1 ≤ i -> S54Sel st i x0 j y e ->
    (j=i /\ y=x0) \/ ∃ y0 e0,S54Sel st i x0 (j / 2) y0 e0 /\ y=if j % 2=0 then e0.li else e0.ri
 | .tip es,i,x0,j,y,e,_,h => .inl ⟨h.1,h.2.1⟩
 | .join es l r _ _,i,x0,j,y,e,hi,h => by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨hx0,hl | hr⟩
  · exact .inl ⟨rfl,rfl⟩
  · rcases S54Sel.up (by om) hl with ⟨rfl,rfl⟩ | ⟨y0,e0,h1,h2⟩
    · exact .inr ⟨x0,es.getD x0 default,.inl ⟨by om,rfl,hx0,rfl⟩,by simp⟩
    · exact .inr ⟨y0,e0,.inr ⟨hx0,.inl h1⟩,h2⟩
  · rcases S54Sel.up (by om) hr with ⟨rfl,rfl⟩ | ⟨y0,e0,h1,h2⟩
    · exact .inr ⟨x0,es.getD x0 default,.inl ⟨by om,rfl,hx0,rfl⟩,by simp⟩
    · exact .inr ⟨y0,e0,.inr ⟨hx0,.inr h1⟩,h2⟩
structure S54PSrc (T:Tab) (c:Ctx) (tl tr:Tr) (k:Nat) (l r:PSt) (x1 x2:Nat)
    (s:MachineState):Prop where
 fl:Fits T c tl 2 k 0
 fr:Fits T c tr 3 k 1
 wl:Wf tl l
 wr:Wf tr r
 hx1:x1 < l.es.length
 hx2:x2 < r.es.length
 el:EntT T s 2 l
 er:EntT T s 3 r
private theorem S54Sel.at_ent {T:Tab} {c:Ctx} {s:MachineState} :
    ∀ {t:Tr} {i k x j x0 y:Nat} {st:PSt} {e:PEnt},
     Fits T c t i k x -> Wf t st -> 2 ≤ i -> EntT T s i st -> S54Sel st i x0 j y e ->
     T.Nd j /\ EntAt s (T.eb j) y e /\ y < T.room j
 | .tip r,i,_,_,j,x0,y,.tip es,e,hF,_,hi,hE,h => by
  obtain ⟨rfl,rfl,hy,rfl⟩:=h
  exact ⟨⟨hi,hF.2.1⟩,hE.1 y hy,hy.trans_le hE.2⟩
 | .join ..,i,_,_,j,x0,y,.join es l r _ _,e,hF,hwf,hi,hE,h => by
  rcases h with ⟨rfl,rfl,hy,rfl⟩ | ⟨_,hl | hr⟩
  · have h1:=hE.1 (by om)
    exact ⟨⟨hi,by have:=hF.2.1;omega⟩,h1.1 y hy,hy.trans_le h1.2⟩
  · exact S54Sel.at_ent hF.2.2.2.2.2.1 hwf.2.2.1 (by om) hE.2.1 hl
  · exact S54Sel.at_ent hF.2.2.2.2.2.2 hwf.2.2.2 (by om) hE.2.2 hr
 | .tip _,_,_,_,_,_,_,.join ..,_,_,hwf,_,_,_ => hwf.elim
 | .join ..,_,_,_,_,_,_,.tip _,_,_,hwf,_,_,_ => hwf.elim
theorem S54PSrc.at {nds:List (List Node)} {c:Ctx} {tl tr:Tr} {k:Nat} {l r:PSt}
    {x1 x2 j y:Nat} {e:PEnt} {s:MachineState}
    (P:S54PSrc (s54T nds) c tl tr k l r x1 x2 s) (h:S54Sel2 l r x1 x2 j y e) :
    (s54T nds).Nd j /\ EntAt s ((s54T nds).eb j) y e /\ y < (s54T nds).room j:=by
 rcases h with hl | hr
 · exact S54Sel.at_ent P.fl P.wl (by dc) P.el hl
 · exact S54Sel.at_ent P.fr P.wr (by dc) P.er hr
private theorem s54_entT_out {nds:List (List Node)} {c:Ctx} {s u:MachineState} {rs:List (Nat × Nat)}
    (ho:MemEqOutside rs s u) (hdisj:∀ r ∈ rs,r.2 ≤ 0x190000 \/ S54_ENT_HI ≤ r.1) :
    ∀ {t:Tr} {i k x:Nat} {st:PSt},
     Fits (s54T nds) c t i k x -> Wf t st -> 2 ≤ i -> EntT (s54T nds) s i st -> EntT (s54T nds) u i st
 | .tip r,i,_,_,.tip es,hF,_,hi,hE => by
  have heb:=s54_eb_ok nds ⟨hi,hF.2.1⟩
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  refine ⟨Wk.ents_frame (fun y hy z hz => ho _ fun r hr => by
   rw [BVN (by have:=hE.2;simp only [S54_ENT_HI] at *;om)]
   rcases hdisj r hr with h | h <;> have:=hE.2 <;> simp only [S54_ENT_HI] at*<;> om) hE.1,hE.2⟩
 | .join ..,i,_,_,.join es l r _ _,hF,hwf,hi,hE => by
  have heb:=s54_eb_ok nds ⟨hi,by have:=hF.2.1;omega⟩
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  refine ⟨fun _ => ⟨Wk.ents_frame (fun y hy z hz => ho _ fun r' hr' => by
   have:=(hE.1 (by om)).2
   rw [BVN (by simp only [S54_ENT_HI] at *;om)]
   rcases hdisj r' hr' with h | h <;> simp only [S54_ENT_HI] at*<;> om) (hE.1 (by om)).1,(hE.1 (by om)).2⟩,
   s54_entT_out ho hdisj hF.2.2.2.2.2.1 hwf.2.2.1 (by om) hE.2.1,
   s54_entT_out ho hdisj hF.2.2.2.2.2.2 hwf.2.2.2 (by om) hE.2.2⟩
 | .tip _,_,_,_,.join ..,_,hwf,_,_ => hwf.elim
 | .join ..,_,_,_,.tip _,_,hwf,_,_ => hwf.elim
theorem S54PSrc.out {nds:List (List Node)} {c:Ctx} {tl tr:Tr} {k:Nat} {l r:PSt}
    {x1 x2:Nat} {s u:MachineState} {rs:List (Nat × Nat)}
    (P:S54PSrc (s54T nds) c tl tr k l r x1 x2 s)
    (ho:MemEqOutside rs s u)
    (hdisj:∀ r ∈ rs,r.2 ≤ 0x190000 \/ S54_ENT_HI ≤ r.1) :
    S54PSrc (s54T nds) c tl tr k l r x1 x2 u :=
 ⟨P.fl,P.fr,P.wl,P.wr,P.hx1,P.hx2,
  s54_entT_out ho hdisj P.fl P.wl (by dc) P.el,
  s54_entT_out ho hdisj P.fr P.wr (by dc) P.er⟩
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
