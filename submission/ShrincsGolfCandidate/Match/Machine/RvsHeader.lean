import ShrincsGolfCandidate.Match.Machine.SignTop
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
namespace RvsHeaderP
def saltCode : List (BitVec 32):=[
  0x0001a2b7#32,
  0x0002b303#32,
  0x0082b383#32,
  0x000012b7#32,
  0x0662b023#32,
  0x0672b423#32
]
def stripCode : List (BitVec 32):=[
  0x00003337#32,
  0x52033383#32,
  0x52833403#32,
  0x0133d393#32,
  0x02d41493#32,
  0x009383b3#32,
  0x01345413#32,
  0x000784b7#32,
  0xa1048493#32,
  0x02945533#32,
  0x029475b3#32,
  0x02059593#32,
  0x0203d613#32,
  0x00c585b3#32,
  0x0295d633#32,
  0x0295f5b3#32,
  0x02059593#32,
  0x02039393#32,
  0x0203d393#32,
  0x007585b3#32,
  0x0295d5b3#32,
  0x02061613#32,
  0x00b605b3#32,
  0x08b2b823#32,
  0x08a2bc23#32
]
def strip0 : List (BitVec 32):=stripCode.take 11
def strip1 : List (BitVec 32):=(stripCode.drop 11).take 5
def strip2 : List (BitVec 32):=(stripCode.drop 16).take 9
shrincs_block saltBlk      :=symRun {} saltCode       0x1000#64 6
shrincs_block strip0Blk    :=symRun {} strip0         0x1000#64 11
shrincs_block strip1Blk    :=symRun {} strip1         0x1000#64 5
shrincs_block strip2Blk    :=symRun {} strip2         0x1000#64 9
theorem salt_words_of_spill {s : MachineState} {x : BitVec 256} {fuel i j : Nat} {pos : HTPos}
    (hspill : Resume.Spill s x fuel i j pos) :
    let r:=saltAt (saltSeed x) i
    s.getMem 0x1a000#64=r.extractLsb' 0 64 /\
    s.getMem 0x1a008#64=(r.extractLsb' 64 SALT_HI).setWidth 64:=by
  intro r
  have he : StrideRun.value (s.getMem 0x1a000#64) (s.getMem 0x1a008#64)=r.toNat :=
    hspill.salt.trans (StrideRun.salt_eq x i).symm
  have hl:=(s.getMem 0x1a000#64).isLt
  have hr : r.toNat < 2 ^ 91:=r.isLt
  unfold StrideRun.value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,
      SALT_HI,SALT_BITS] <;> omega
theorem salt_run {im : Image} {pc : Word} (hc : CodeAt im pc saltCode)
    {s : MachineState} (hpc : s.pc=pc)
    {x : BitVec 256} {fuel i j : Nat} {pos : HTPos} (hspill : Resume.Spill s x fuel i j pos) :
    let r:=saltAt (saltSeed x) i
    ∃ t,Steps im s 6 6 t /\ t.pc=pc+24#64 /\ t.getReg .x5=0x1000#64 /\
      t.getMem ADDR_R97=r.extractLsb' 0 64 /\
      t.getMem (ADDR_R97+8#64)=(r.extractLsb' 64 SALT_HI).setWidth 64 /\
      MemEqOutside [(0x1060,0x1070)] s t:=by
  intro r
  obtain ⟨hw0,hw1⟩:=salt_words_of_spill hspill
  have hst:=symRun_reloc saltBlk rfl hc s hpc (by
    simp only [Result.obligs,saltBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];try decide)
  set t:=saltBlk.res.st.toState s (saltBlk.res.pc.eval s+(pc - 0x1000#64))
  have hm : MemEqOutside [(0x1060,0x1070)] s t:=by
    intro a ha
    have hout:=ha (0x1060,0x1070) List.mem_cons_self
    rw [show t=_ from rfl,SymState.toState_getMem,memEval_eq_of_ne]
    intro kv hkv heq
    simp only [saltBlk.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl <;> (subst a;simp [Addr.eval] at hout)
  refine ⟨t,hst,bv_reloc_pc0 pc 24#64,rfl,?_,?_,hm⟩
  · simpa [t,SymState.toState_getMem,saltBlk.res,memEval,Addr.eval,E.eval,ADDR_R97] using hw0
  · simpa [t,SymState.toState_getMem,saltBlk.res,memEval,Addr.eval,E.eval,ADDR_R97] using hw1
private theorem getLastD_indep {α : Type} (y : α) (ys : List α) (d₁ d₂ : α) :
    (y :: ys).getLastD d₁=(y :: ys).getLastD d₂:=by
  induction ys generalizing y d₁ d₂ with
  | nil => rfl
  | cons z zs ih => exact ih z y d₂
private theorem getD_last_eq_getLastD {α : Type} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getD (xs.length - 1) d=xs.getLastD d /\ xs.getLastD d ∈ xs:=by
  induction xs generalizing d with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      obtain ⟨h1,h2⟩:=ih d (List.cons_ne_nil y ys)
      have hsame:=getLastD_indep y ys x d
      change (y :: ys).getD ((y :: ys).length - 1) d=(y :: ys).getLastD x /\
        (y :: ys).getLastD x ∈ x :: y :: ys
      rw [hsame]
      exact ⟨h1,List.mem_cons_of_mem x h2⟩
theorem top_slot_of_layers {s : MachineState} {gd : PairedVerify.Item} {f : FtsOut} {os : Nat -> LayerOut}
    (hlim : Limits gd f os) (hl : ∀ l < 4,LayerInMem s gd.pos l (os l)) :
    NodeAt s 0x3520#64 ((os 3).path.getLastD 0) /\ InMerkle ((os 3).path.getLastD 0):=by
  have h0 : shallow 0 gd.pos.lf0.val=0:=if_neg (Nat.not_le.mpr gd.pos.lf0.isLt)
  have h2 : shallow 2 gd.pos.lf2.val=0:=if_neg (Nat.not_le.mpr gd.pos.lf2.isLt)
  have flags (l x : Nat) : shallow l x=0 \/ shallow l x=1:=by unfold shallow;split <;> simp
  have hslot : laySlot gd.pos 3+layLen gd.pos 3=36 /\ 8 ≤ pathLen 3 (gd.pos.leafAt 3):=by
    simp only [laySlot,layLen,pathLen,HTPos.uLog,HTPos.sh,HTPos.leafAt,h0,h2]
    rcases flags 1 gd.pos.lf1.val with h1 | h1 <;> rcases flags 3 gd.pos.lf3.val with h3 | h3 <;>
      rw [h1,h3] <;> decide
  have hlen : (os 3).path.length=pathLen 3 (gd.pos.leafAt 3):=hlim.lengths 3 (by decide)
  have hne : (os 3).path ≠ []:=by
    intro hemp;rw [hemp] at hlen;simp at hlen;omega
  have hidx_lt : layLen gd.pos 3 < pathLen 3 (gd.pos.leafAt 3) - 1:=by
    unfold layLen;simp;omega
  have hidx_last : layLen gd.pos 3+1=(os 3).path.length - 1:=by
    rw [hlen];unfold layLen;simp;omega
  obtain ⟨hgetLast0,hmem⟩:=getD_last_eq_getLastD (os 3).path 0 hne
  have hgetLast : (os 3).path.getD (layLen gd.pos 3+1) 0=(os 3).path.getLastD 0:=by
    rw [hidx_last];exact hgetLast0
  have hnode:=(hl 3 (by decide)).path (layLen gd.pos 3) hidx_lt
  rw [hslot.1,hgetLast] at hnode
  exact ⟨hnode,hlim.values 3 (by decide) _ hmem⟩
private theorem strip_div_math (nd : Node) (hnd : InMerkle nd) :
    let lo:=(nodeLo0 nd).toNat
    let hi:=(nodeLo1 nd).toNat
    let xLo:=lo / 2 ^ 19+(hi % 2 ^ 19)*2 ^ 45
    let xHi:=hi / 2 ^ 19
    let D:=490000
    let qHi:=xHi / D
    let rHi:=xHi % D
    let v1:=rHi*2 ^ 32+xLo / 2 ^ 32
    let q1:=v1 / D
    let r1:=v1 % D
    let v0:=r1*2 ^ 32+xLo % 2 ^ 32
    let q0:=v0 / D
    xLo < 2 ^ 64 /\ xHi < 2 ^ 64 /\ v1 < 2 ^ 64 /\ v0 < 2 ^ 64 /\
    qHi < 2 ^ 64 /\ q1 < 2 ^ 32 /\ q0 < 2 ^ 32 /\
    (authTopStrip nd).1 % 2 ^ 64=q1*2 ^ 32+q0 /\
    (authTopStrip nd).1 / 2 ^ 64=qHi:=by
  intro lo hi xLo xHi D qHi rHi v1 q1 r1 v0 q0
  have h128 : nd.toNat < 2 ^ 128:=lt_of_lt_of_le hnd (by decide)
  have hlo : lo=nd.toNat % 2 ^ 64:=by
    simp [lo,nodeLo0,BitVec.extractLsb'_toNat]
  have hhi : hi=nd.toNat / 2 ^ 64:=by
    simp only [hi,nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact h128))
  have hlo_lt : lo < 2 ^ 64:=(nodeLo0 nd).isLt
  have hhi_lt : hi < 2 ^ 64:=(nodeLo1 nd).isLt
  have hDpos : 0 < D:=by decide
  have hxLo_lt : xLo < 2 ^ 64:=by
    have h1 : lo / 2 ^ 19 < 2 ^ 45:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo_lt (by decide))
    have h2 : hi % 2 ^ 19 < 2 ^ 19:=Nat.mod_lt _ (by decide)
    have h3 : (hi % 2 ^ 19+1)*2 ^ 45 ≤ 2 ^ 19*2 ^ 45:=Nat.mul_le_mul_right _ h2
    have h4 : (2 : Nat) ^ 19*2 ^ 45=2 ^ 64:=by decide
    dsimp only [xLo];linarith
  have hxHi_lt : xHi < 2 ^ 64:=lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
  have hrHi_lt : rHi < D:=Nat.mod_lt _ hDpos
  have hr1_lt : r1 < D:=Nat.mod_lt _ hDpos
  have hr0_lt : v0 % D < D:=Nat.mod_lt _ hDpos
  have hxLo_div : xLo / 2 ^ 32 < 2 ^ 32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hxLo_lt (by decide))
  have hxLo_mod : xLo % 2 ^ 32 < 2 ^ 32:=Nat.mod_lt _ (by decide)
  have hv1_ltD : v1 < D*2 ^ 32:=by
    have h1 : (rHi+1)*2 ^ 32 ≤ D*2 ^ 32:=Nat.mul_le_mul_right _ hrHi_lt
    dsimp only [v1];linarith
  have hv0_ltD : v0 < D*2 ^ 32:=by
    have h1 : (r1+1)*2 ^ 32 ≤ D*2 ^ 32:=Nat.mul_le_mul_right _ hr1_lt
    dsimp only [v0];linarith
  have hv1_64 : v1 < 2 ^ 64:=lt_of_lt_of_le hv1_ltD (by decide)
  have hv0_64 : v0 < 2 ^ 64:=lt_of_lt_of_le hv0_ltD (by decide)
  have hqHi_64 : qHi < 2 ^ 64:=lt_of_le_of_lt (Nat.div_le_self _ _) hxHi_lt
  have hq1_32 : q1 < 2 ^ 32:=Nat.div_lt_of_lt_mul hv1_ltD
  have hq0_32 : q0 < 2 ^ 32:=Nat.div_lt_of_lt_mul hv0_ltD
  have hX : nd.toNat / 2 ^ 19=xHi*2 ^ 64+xLo:=by
    have hsplit : nd.toNat=2 ^ 19*(xHi*2 ^ 64+xLo)+lo % 2 ^ 19:=by
      have hdm:=Nat.div_add_mod nd.toNat (2 ^ 64)
      have hdm_lo:=Nat.div_add_mod lo (2 ^ 19)
      have hdm_hi:=Nat.div_add_mod hi (2 ^ 19)
      have hp1 : (2 : Nat) ^ 64=2 ^ 45*2 ^ 19:=by decide
      dsimp only [xHi,xLo]
      rw [← hlo,← hhi] at hdm
      nlinarith
    rw [hsplit,Nat.mul_add_div (by decide),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)),Nat.add_zero]
  have hQ_eq : (authTopStrip nd).1=qHi*2 ^ 64+(q1*2 ^ 32+q0):=by
    have hstrip : (authTopStrip nd).1=(nd.toNat / 2 ^ 19) / D:=by
      unfold authTopStrip
      dsimp only
      rw [Nat.div_div_eq_div_mul]
      rfl
    rw [hstrip,hX]
    have hdm_hi:=Nat.div_add_mod xHi D
    have hdm_v1:=Nat.div_add_mod v1 D
    have hdm_v0:=Nat.div_add_mod v0 D
    have hdm_xLo:=Nat.div_add_mod xLo (2 ^ 32)
    have hp64 : (2 : Nat) ^ 64=2 ^ 32*2 ^ 32:=by decide
    have hdecomp : xHi*2 ^ 64+xLo=D*(qHi*2 ^ 64+(q1*2 ^ 32+q0))+v0 % D:=by
      have hv1_def : v1=rHi*2 ^ 32+xLo / 2 ^ 32:=rfl
      have hv0_def : v0=r1*2 ^ 32+xLo % 2 ^ 32:=rfl
      have hqHi_def : D*qHi+rHi=xHi:=hdm_hi
      have hq1_def : D*q1+r1=v1:=hdm_v1
      have hq0_def : D*q0+v0 % D=v0:=hdm_v0
      nlinarith
    rw [hdecomp,Nat.mul_add_div hDpos,Nat.div_eq_of_lt hr0_lt,Nat.add_zero]
  have hlow_lt : q1*2 ^ 32+q0 < 2 ^ 64:=by
    have h1 : (q1+1)*2 ^ 32 ≤ 2 ^ 32*2 ^ 32:=Nat.mul_le_mul_right _ hq1_32
    have h2 : (2 : Nat) ^ 32*2 ^ 32=2 ^ 64:=by decide
    linarith
  refine ⟨hxLo_lt,hxHi_lt,hv1_64,hv0_64,hqHi_64,hq1_32,hq0_32,?_,?_⟩
  · rw [hQ_eq,Nat.add_comm (qHi*2 ^ 64),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hlow_lt]
  · rw [hQ_eq,Nat.add_comm (qHi*2 ^ 64),Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlow_lt,Nat.zero_add]
private theorem bv_shl_toNat' (x : Word) (k : Nat) (hk : k < 64) :
    (x <<< k).toNat=(x.toNat % 2 ^ (64 - k))*2 ^ k:=by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64=2 ^ (64 - k)*2 ^ k:=by rw [← pow_add];congr 1;omega
  rw [h64,Nat.mul_mod_mul_right]
private theorem bv_shr_toNat' (x : Word) (k : Nat) :
    (x >>> k).toNat=x.toNat / 2 ^ k:=by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
theorem strip_run {im : Image} {pc : Word} (hc : CodeAt im pc stripCode)
    {s : MachineState} (hpc : s.pc=pc) (hx5 : s.getReg .x5=0x1000#64)
    {nd : Node} (hnd : InMerkle nd) (hnode : NodeAt s 0x3520#64 nd) :
    ∃ t,Steps im s 25 40 t /\ t.pc=pc+100#64 /\
      W2At t ADDR_CARRY (authTopStrip nd).1 /\
      MemEqOutside [(0x1090,0x10a0)] s t:=by
  set lo:=(nodeLo0 nd).toNat
  set hi:=(nodeLo1 nd).toNat
  set xLo:=lo / 2 ^ 19+(hi % 2 ^ 19)*2 ^ 45
  set xHi:=hi / 2 ^ 19
  set D : Nat:=490000
  set qHi:=xHi / D
  set rHi:=xHi % D
  set v1:=rHi*2 ^ 32+xLo / 2 ^ 32
  set q1:=v1 / D
  set r1:=v1 % D
  set v0:=r1*2 ^ 32+xLo % 2 ^ 32
  set q0:=v0 / D
  obtain ⟨hxLo_64,hxHi_64,hv1_64,hv0_64,hqHi_64,hq1_32,hq0_32,hQ_mod,hQ_div⟩ :=
    strip_div_math nd hnd
  have hDne : (BitVec.ofNat 64 D : Word) ≠ 0#64:=by decide
  have hrHi_64 : rHi < 2 ^ 64:=lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hr1_64 : r1 < 2 ^ 64:=lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hq1_64 : q1 < 2 ^ 64:=lt_trans hq1_32 (by decide)
  have hq0_64 : q0 < 2 ^ 64:=lt_trans hq0_32 (by decide)
  have hc0 : CodeAt im pc strip0:=by simpa [strip0] using CodeAt.sub hc 0 11 (by decide)
  have hs0:=symRun_reloc strip0Blk rfl hc0 s hpc (by
    simp only [Result.obligs,strip0Blk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];try decide)
  set u1:=strip0Blk.res.st.toState s (strip0Blk.res.pc.eval s+(pc - 0x1000#64)) with hu1_def
  have hu1_pc : u1.pc=pc+44#64:=bv_reloc_pc0 pc 44#64
  have hu1_mem : ∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have hu1_x5 : u1.getReg .x5=0x1000#64 :=
    (SymState.regsPreserved (clob:=[.x6,.x7,.x8,.x9,.x10,.x11]) rfl s _ .x5 (by decide)).trans hx5
  have hxLo_bv : (nodeLo0 nd >>> 19)+(nodeLo1 nd <<< 45)=w xLo:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,bv_shr_toNat',bv_shl_toNat' _ 45 (by decide),w,
      bv_ofNat_toNat_of_lt hxLo_64,Nat.mod_eq_of_lt hxLo_64]
  have hxHi_bv : nodeLo1 nd >>> 19=w xHi:=by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat',w,bv_ofNat_toNat_of_lt hxHi_64]
  have hu1_x7 : u1.getReg .x7=w xLo:=by
    have h0:=hnode.1;have h1:=hnode.2.1
    change s.getMem 0x3520#64=nodeLo0 nd at h0
    change s.getMem 0x3528#64=nodeLo1 nd at h1
    simp only [hu1_def,SymState.toState_getReg,strip0Blk.res,RegFile.get,E.eval,BinOp.eval,
      Addr.eval,h0,h1]
    exact hxLo_bv
  have hu1_x9 : u1.getReg .x9=w D:=rfl
  have hu1_x10 : u1.getReg .x10=w qHi:=by
    have h1:=hnode.2.1;change s.getMem 0x3528#64=nodeLo1 nd at h1
    simp only [hu1_def,SymState.toState_getReg,strip0Blk.res,RegFile.get,E.eval,BinOp.eval,
      Addr.eval,h1]
    change rv64_divu (nodeLo1 nd >>> 19) (w D)=w qHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64),bv_ofNat_toNat_of_lt hqHi_64]
  have hu1_x11 : u1.getReg .x11=w rHi:=by
    have h1:=hnode.2.1;change s.getMem 0x3528#64=nodeLo1 nd at h1
    simp only [hu1_def,SymState.toState_getReg,strip0Blk.res,RegFile.get,E.eval,BinOp.eval,
      Addr.eval,h1]
    change rv64_remu (nodeLo1 nd >>> 19) (w D)=w rHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64),bv_ofNat_toNat_of_lt hrHi_64]
  have hc1 : CodeAt im (pc+44#64) strip1:=by simpa [strip1] using CodeAt.sub hc 11 5 (by decide)
  have hs1:=symRun_reloc strip1Blk rfl hc1 u1 hu1_pc (by simp [Result.obligs,strip1Blk.res,Oblig.all])
  set u2:=strip1Blk.res.st.toState u1 (strip1Blk.res.pc.eval u1+((pc+44#64) - 0x1000#64)) with hu2_def
  have hu2_pc : u2.pc=pc+64#64:=by
    simp only [hu2_def,SymState.toState_pc,strip1Blk.res,E.eval]
    exact bv_reloc_off pc 44#64 _ 64#64 rfl
  have hu2_reg : RegsPreserved [.x11,.x12] u1 u2:=SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a,u2.getMem a=u1.getMem a:=SymState.memEq_of_nil rfl u1 _
  have hv1_bv : (w rHi <<< 32)+(w xLo >>> 32)=w v1:=by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add,bv_shl_toNat' _ 32 (by decide),bv_shr_toNat',
      bv_ofNat_toNat_of_lt hrHi_64,bv_ofNat_toNat_of_lt hxLo_64,bv_ofNat_toNat_of_lt hv1_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mod_eq_of_lt hv1_64]
  have hu2_x12 : u2.getReg .x12=w q1:=by
    simp only [hu2_def,SymState.toState_getReg,strip1Blk.res,RegFile.get,E.eval,BinOp.eval,
      hu1_x7,hu1_x9,hu1_x11]
    change rv64_divu ((w rHi <<< 32)+(w xLo >>> 32)) (w D)=w q1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64),bv_ofNat_toNat_of_lt hq1_64]
  have hu2_x11 : u2.getReg .x11=w r1:=by
    simp only [hu2_def,SymState.toState_getReg,strip1Blk.res,RegFile.get,E.eval,BinOp.eval,
      hu1_x7,hu1_x9,hu1_x11]
    change rv64_remu ((w rHi <<< 32)+(w xLo >>> 32)) (w D)=w r1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64),bv_ofNat_toNat_of_lt hr1_64]
  have hu2_x5 : u2.getReg .x5=0x1000#64:=(hu2_reg .x5 (by decide)).trans hu1_x5
  have hu2_x7 : u2.getReg .x7=w xLo:=(hu2_reg .x7 (by decide)).trans hu1_x7
  have hu2_x9 : u2.getReg .x9=w D:=(hu2_reg .x9 (by decide)).trans hu1_x9
  have hu2_x10 : u2.getReg .x10=w qHi:=(hu2_reg .x10 (by decide)).trans hu1_x10
  have hc2 : CodeAt im (pc+64#64) strip2:=by simpa [strip2] using CodeAt.sub hc 16 9 (by decide)
  have hs2:=symRun_reloc strip2Blk rfl hc2 u2 hu2_pc (by
    simp only [Result.obligs,strip2Blk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,hu2_x5];try decide)
  set u3:=strip2Blk.res.st.toState u2 (strip2Blk.res.pc.eval u2+((pc+64#64) - 0x1000#64)) with hu3_def
  have hu3_pc : u3.pc=pc+100#64:=by
    simp only [hu3_def,SymState.toState_pc,strip2Blk.res,E.eval]
    exact bv_reloc_off pc 64#64 _ 100#64 rfl
  have hv0_bv : (w r1 <<< 32)+((w xLo <<< 32) >>> 32)=w v0:=by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add,bv_shl_toNat' _ 32 (by decide),bv_shr_toNat',bv_shl_toNat' _ 32 (by decide),
      bv_ofNat_toNat_of_lt hr1_64,bv_ofNat_toNat_of_lt hxLo_64,bv_ofNat_toNat_of_lt hv0_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mul_div_cancel _ (by decide),Nat.mod_eq_of_lt hv0_64]
  have hq0_bv : rv64_divu ((w r1 <<< 32)+((w xLo <<< 32) >>> 32)) (w D)=w q0:=by
    rw [hv0_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hv0_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64),bv_ofNat_toNat_of_lt hq0_64]
  have hQLo_bv : (w q1 <<< 32)+w q0=BitVec.ofNat 64 (authTopStrip nd).1:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,bv_shl_toNat' _ 32 (by decide),w,w,
      bv_ofNat_toNat_of_lt hq1_64,bv_ofNat_toNat_of_lt hq0_64,
      Nat.mod_eq_of_lt hq1_32,BitVec.toNat_ofNat,hQ_mod]
    have hlow : q1*2 ^ 32+q0 < 2 ^ 64:=by
      have hq0' : q0 < 2 ^ 32:=hq0_32
      have h1 : (q1+1)*2 ^ 32 ≤ 2 ^ 32*2 ^ 32:=Nat.mul_le_mul_right _ hq1_32
      have h2 : (2 : Nat) ^ 32*2 ^ 32=2 ^ 64:=by decide
      linarith [hq0']
    exact Nat.mod_eq_of_lt hlow
  have hW2 : W2At u3 ADDR_CARRY (authTopStrip nd).1:=by
    constructor
    · simp only [hu3_def,SymState.toState_getMem,strip2Blk.res,memEval,Addr.eval,E.eval,
        BinOp.eval,hu2_x5,hu2_x7,hu2_x9,hu2_x11,hu2_x12,ADDR_CARRY]
      change (if (0x1090#64 : Word)=0x1098#64 then _ else if (0x1090#64 : Word)=0x1090#64 then
        (w q1 <<< 32)+rv64_divu ((w r1 <<< 32)+((w xLo <<< 32) >>> 32)) (w D) else _)=_
      rw [if_neg (by decide),if_pos rfl,hq0_bv,hQLo_bv]
    · simp only [hu3_def,SymState.toState_getMem,strip2Blk.res,memEval,Addr.eval,E.eval,
        BinOp.eval,hu2_x5,hu2_x10,ADDR_CARRY]
      change (if (0x1098#64 : Word)=0x1098#64 then w qHi else _)=BitVec.ofNat 64 ((authTopStrip nd).1 / 2 ^ 64)
      rw [if_pos rfl,hQ_div]
  have hm : MemEqOutside [(0x1090,0x10a0)] s u3:=by
    intro a ha
    have hout:=ha (0x1090,0x10a0) List.mem_cons_self
    rw [hu3_def,SymState.toState_getMem,memEval_eq_of_ne]
    · exact (hu2_mem a).trans (hu1_mem a)
    · intro kv hkv heq
      simp only [strip2Blk.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval,E.eval,hu2_x5] at heq;subst a;revert hout;decide)
  exact ⟨u3,Steps.of_eq ((hs0.trans hs1).trans hs2)
    (by simp [strip0Blk.res,strip1Blk.res,strip2Blk.res])
    (by simp [strip0Blk.res,strip1Blk.res,strip2Blk.res]),hu3_pc,hW2,hm⟩
def packSetup : List (BitVec 32):=[0x00fa0137,0x3e5000ef]
def haltPrep : List (BitVec 32):=[0x00100293,0x00000513]
def code:=saltCode ++ stripCode ++ packSetup ++ haltPrep ++ [0x00000073#32]
theorem length : code.length=36:=rfl
shrincs_block setupBlk:=symRun {} packSetup 0x4070#64 2
shrincs_block haltBlk:=symRun {} haltPrep 0x4078#64 2
end RvsHeaderP
def headerCode : List (BitVec 32):=RvsHeaderP.code
theorem header_fits : headerCode.length ≤ 36:=by decide
open RvsHeaderP in
theorem header_run {im : Image} (hc : CodeAt im 0x3ff4 headerCode) : HeaderSpec im:=by
  intro hfields hpack s gd f os x fuel i j hpc hro hrt hspill hdig hlim hfts hlayers
  have hsalt : CodeAt im 0x3ff4#64 saltCode:=CodeAt.sub hc 0 6 (by decide)
  have hstrip : CodeAt im 0x400c#64 stripCode:=CodeAt.sub hc 6 25 (by decide)
  have hsetup : CodeAt im 0x4070#64 RvsHeaderP.packSetup:=CodeAt.sub hc 31 2 (by decide)
  have hhalt : CodeAt im 0x4078#64 haltPrep:=CodeAt.sub hc 33 2 (by decide)
  have hecall : CodeAt im 0x4080#64 [0x73#32]:=CodeAt.sub hc 35 1 (by decide)
  obtain ⟨s1,hs1,hs1_pc,hs1_x5,hs1_r0,hs1_r1,hs1_fr⟩ :=
    RvsHeaderP.salt_run hsalt hpc hspill
  obtain ⟨htop_node,htop_merkle⟩:=RvsHeaderP.top_slot_of_layers hlim hlayers
  have htop_node1 : NodeAt s1 0x3520#64 ((os 3).path.getLastD 0) :=
    ⟨(hs1_fr _ (by simp)).trans htop_node.1,
     (hs1_fr _ (by simp)).trans htop_node.2.1,
     (hs1_fr _ (by simp)).trans htop_node.2.2⟩
  obtain ⟨s2,hs2,hs2_pc,hs2_carry,hs2_fr⟩ :=
    RvsHeaderP.strip_run hstrip hs1_pc hs1_x5 htop_merkle htop_node1
  let s3:=setupBlk.res.toState s2
  have hs3 : Steps im s2 2 2 s3:=symRun_sound setupBlk hsetup s2 hs2_pc trivial
  have hs3_x2 : s3.getReg .x2=0xfa0000#64:=rfl
  have hs3_x1 : s3.getReg .x1=0x4078#64:=by
    simp only [s3,Result.toState_getReg,setupBlk.res,RegFile.get,E.eval,BinOp.eval]
    try decide
  have hfr_all : MemEqOutside [(0x1060,0x1070),(0x1090,0x10a0)] s s3 :=
    across hs1_fr hs2_fr
  have hkeep_ge (a : Word) (ha : 0x1578 ≤ a.toNat) : s3.getMem a=s.getMem a :=
    hfr_all a (by intro rng hrng;simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
                  rcases hrng with rfl | rfl <;> omega)
  have hnode_ge {n : Nat} {y : Node} (hn : 0x1578 ≤ n) (hhi : n+16 < 2 ^ 64)
      (h : NodeAt s (BitVec.ofNat 64 n) y) : NodeAt s3 (BitVec.ofNat 64 n) y:=by
    have h0 : (BitVec.ofNat 64 n).toNat=n:=bv_ofNat_toNat_of_lt (by omega)
    have h8 : (BitVec.ofNat 64 n+8#64).toNat=n+8:=by
      rw [show (8#64 : Word)=BitVec.ofNat 64 8 from rfl,bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
    have h16 : (BitVec.ofNat 64 n+16#64).toNat=n+16:=by
      rw [show (16#64 : Word)=BitVec.ofNat 64 16 from rfl,bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨(hkeep_ge _ (by omega)).trans h.1,(hkeep_ge _ (by omega)).trans h.2.1,
           (hkeep_ge _ (by omega)).trans h.2.2⟩
  have hro3 : Survive.RodataAt s3:=by
    intro idx hidx
    have hlen : verifyData.length=50032:=verifyData_length
    rw [hlen] at hidx
    refine (hkeep_ge _ ?_).trans (hro idx (by rw [hlen];exact hidx))
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD;omega)]
    unfold RO_FOLD_ODD;omega
  have hfts3 : FtsInMem s3 (PairedVerify.old gd) f:=by
    have hlg:=FtsSignP.uLog_mem (PairedVerify.old gd).pos
    refine ⟨hnode_ge (by decide) (by decide) hfts.guard,
      fun idx hidx => hnode_ge (by unfold slotA;omega) (by unfold slotA;omega) (hfts.edges idx hidx),
      fun k hk => hnode_ge (by unfold mnodeA;omega) (by unfold mnodeA;omega) (hfts.path k hk),
      ?_⟩
    unfold NonceAt
    exact (hkeep_ge _ (by decide)).trans hfts.nonce
  have hlayers3 : ∀ l < 4,LayerInMem s3 gd.pos l (os l):=by
    intro l hl
    have hl_s:=hlayers l hl
    refine ⟨?_,?_,?_,?_,?_⟩
    · refine (hfr_all _ ?_).trans hl_s.ctr
      have ha : (ADDR_CTRS+BitVec.ofNat 64 (8*l)).toNat=0x1070+8*l:=by
        rw [show (ADDR_CTRS : Word)=BitVec.ofNat 64 0x1070 from rfl,bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      simp [ha];omega
    · unfold NonceAt
      refine (hkeep_ge _ ?_).trans hl_s.nonce
      rw [show (ADDR_SMALL_DIGS : Word)=BitVec.ofNat 64 0x1a00 from rfl,bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    · have ha0 : (ADDR_CARRY+BitVec.ofNat 64 (16*(l+1))).toNat=0x1090+16*(l+1):=by
        rw [show (ADDR_CARRY : Word)=BitVec.ofNat 64 0x1090 from rfl,bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY+BitVec.ofNat 64 (16*(l+1))+8#64).toNat=0x1090+16*(l+1)+8:=by
        rw [show (ADDR_CARRY : Word)=BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word)=BitVec.ofNat 64 8 from rfl,bv_ofNat_add,bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hfr_all _ (by simp [ha0];omega)).trans hl_s.rem.1,
             (hfr_all _ (by simp [ha8];omega)).trans hl_s.rem.2⟩
    · intro c hc_lt
      have hbound : 1+htChainOff l+c < 200:=by
        interval_cases l <;> simp only [htL,htChainOff] at hc_lt ⊢ <;> omega
      exact hnode_ge (by unfold slotA;omega) (by unfold slotA;omega) (hl_s.chains c hc_lt)
    · intro k hk
      have hlg:=FtsSignP.uLog_mem gd.pos
      have hbound : laySlot gd.pos l+k < 64:=by
        interval_cases l <;> simp [laySlot,layLen,pathLen,htHeight] at hk ⊢ <;> omega
      exact hnode_ge (by unfold mnodeA;omega) (by unfold mnodeA;omega) (hl_s.path k hk)
  have hdig3 : PackLeaves s3 (PairedVerify.old gd):=by
    constructor
    intro l hl
    have ha : (ADDR_POS+BitVec.ofNat 64 (8+8*l)).toNat=0x10e0+(8+8*l):=by
      rw [show (ADDR_POS : Word)=BitVec.ofNat 64 0x10e0 from rfl,bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    exact (hfr_all _ (by simp [ha];omega)).trans (hdig.leaf l hl)
  obtain ⟨henc,hmerkle,hpackmem⟩ :=
    hfields hlim (saltAt_lt (saltSeed x) i) hfts3 hlayers3
      ((hs2_fr _ (by decide)).trans hs1_r0) ((hs2_fr _ (by decide)).trans hs1_r1) hs2_carry
  have hsp3 : SFit.stack s3 80:=by
    unfold SFit.stack;rw [hs3_x2];decide
  have hrt3 : RouteTabAt s3:=hrt.keep fun a lo _ => hkeep_ge a (by omega)
  obtain ⟨u,kp,cp,hkp,hcp,hpack_steps,hret,hbuf⟩ :=
    hpack.mkSig_run s3 (saltAt (saltSeed x) i) (PairedVerify.old gd) f os rfl
      henc hmerkle hro3 hrt3 hpackmem hdig3 hsp3
  have pu : u.pc=0x4078#64:=by rw [hret.1,hs3_x1];decide
  let t:=haltBlk.res.toState u
  have ut : Steps im u 2 2 t:=symRun_sound haltBlk hhalt u pu trivial
  exact ⟨t,6+25+2+kp+2,6+40+2+cp+2,by omega,by omega,
    (((hs1.trans hs2).trans hs3).trans hpack_steps).trans ut,
    (hecall.fetch t rfl).trans decode_ecall,rfl,rfl,fun sig hsig => Option.some.inj hsig ▸ hbuf⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
