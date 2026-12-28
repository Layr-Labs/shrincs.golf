import ShrincsGolfCandidate.Match.Machine.IfaceSign
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
local notation "W6" => BitVec.ofNat 64
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
def carryCode : List (BitVec 32) := [
  0x00400293#32,0x02061613#32,0x0205d313#32,0x00666633#32,0x02d65333#32,0x02d67633#32,0x02059593#32,
  0x02055393#32,0x0075e5b3#32,0x02051513#32,0x00656533#32,0xfff28293#32,0xfc029ae3#32,0x00008067#32]
theorem carryCode_length : carryCode.length=14:=rfl
namespace RvsCarry
private def initC : List (BitVec 32):=carryCode.take 1
private def bodyA : List (BitVec 32):=(carryCode.drop 1).take 5
private def bodyB : List (BitVec 32):=(carryCode.drop 6).take 6
private def bneC  : List (BitVec 32):=(carryCode.drop 12).take 1
shrincs_block symInit := symRun {} initC 0x1000#64 2
shrincs_block symA    := symRun {} bodyA 0x1000#64 6
shrincs_block symB    := symRun {} bodyB 0x1000#64 7
shrincs_block symBne  := symRun {} bneC  0x1000#64 2
private theorem indepInit : allPcIndep initC=true:=rfl
private theorem indepA : allPcIndep bodyA=true:=rfl
private theorem indepB : allPcIndep bodyB=true:=rfl
private theorem indepBne : allPcIndep bneC=true:=rfl
private theorem presInit : regFilePreserved [.x5] symInit.res.st.regs=true:=rfl
private theorem presA : regFilePreserved [.x6,.x12] symA.res.st.regs=true:=rfl
private theorem presB : regFilePreserved [.x5,.x7,.x10,.x11] symB.res.st.regs=true:=rfl
private theorem presBne : regFilePreserved [] symBne.res.st.regs=true:=rfl
private theorem memInit : symInit.res.st.mem=[]:=rfl
private theorem memA : symA.res.st.mem=[]:=rfl
private theorem memB : symB.res.st.mem=[]:=rfl
private theorem memBne : symBne.res.st.mem=[]:=rfl
private theorem sh32 : (32#64 : Word).toNat % 64=32:=rfl
private theorem htCarryT_bounds (l : Nat) (hl : l<4) : 2 ≤ htCarryT l ∧ htCarryT l ≤ 2^16:=by
  interval_cases l <;> dc
private theorem node_toNat_parts (nd : Node) :
    nd.toNat = (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 + nodeHiBit nd * 2 ^ 128 ∧
    nodeHiBit nd < 2 := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  have h0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have h1 : (nodeLo1 nd).toNat = (nd.toNat / 2 ^ 64) % 2 ^ 64 := by
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hq : nd.toNat / 2 ^ 128 < 2 := Nat.div_lt_of_lt_mul (by exact hlt)
  have h2 : nodeHiBit nd = nd.toNat / 2 ^ 128 := by
    unfold nodeHiBit
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hq]
    by_cases hb : nd.toNat / 2 ^ 128 = 1
    · rw [hb]; decide
    · have hz : nd.toNat / 2 ^ 128 = 0 := by omega
      rw [hz]; decide
  have hd0 := Nat.div_add_mod nd.toNat (2 ^ 64)
  have hd1 := Nat.div_add_mod (nd.toNat / 2 ^ 64) (2 ^ 64)
  have hd2 : (nd.toNat / 2 ^ 64) / 2 ^ 64 = nd.toNat / 2 ^ 128 := by
    rw [Nat.div_div_eq_div_mul]; rfl
  rw [hd2] at hd1
  refine ⟨?_, by omega⟩
  rw [h0, h1, h2]
  have h128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  linarith
private theorem pack_div (x y m : Nat) (hm : 0<m) (hy : y<m) : (x*m+y)/m=x:=by
  rw [Nat.mul_comm,Nat.mul_add_div hm,Nat.div_eq_of_lt hy,Nat.add_zero]
private theorem pack_mod (x y m : Nat) (hy : y<m) : (x*m+y)%m=y:=by
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hy]
private theorem pack_lt (x y : Nat) (hx : x<2^32) (hy : y<2^32) : x*2^32+y<2^64:=by
  have : x+1 ≤ 2^32:=hx
  have:=Nat.mul_le_mul_right (2^32) this
  have h64 : (2:Nat)^32*2^32=2^64:=by dc
  linarith
private theorem bv_or_pack (hi lo : Nat) (hhi : hi<2^32) (hlo : lo<2^32) :
    (W6 hi <<< 32) ||| W6 lo = W6 (hi*2^32+lo):=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,hi64,decide_true,Bool.true_and]
  have hadd : (hi*2^32+lo).testBit i = if i<32 then lo.testBit i else hi.testBit (i-32):=by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · have hp : (2:Nat)^32=2^i*2^(32-i):=by rw [← pow_add]; congr 1; om
      have hdiv : (hi*2^32+lo)/2^i=hi*2^(32-i)+lo/2^i:=by
        rw [hp,← Nat.mul_assoc,Nat.mul_comm hi (2^i),Nat.mul_assoc,Nat.mul_add_div (Nat.two_pow_pos _),Nat.mul_comm]
      rw [hdiv]
      have heven : (hi*2^(32-i))%2=0:=by
        obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show 1 ≤ 32-i by om)
        rw [hk,Nat.add_comm,pow_succ,← Nat.mul_assoc,Nat.mul_mod_left]
      simp [Nat.add_mod,heven]
    · have hp : (2:Nat)^i=2^32*2^(i-32):=by rw [← pow_add]; congr 1; om
      rw [hp,← Nat.div_div_eq_div_mul,pack_div hi lo (2^32) (Nat.two_pow_pos 32) hlo]
  rw [hadd]
  by_cases h : i<32
  · have hlt : decide (i<32)=true:=decide_eq_true h
    simp [h,hlt]
  · have hge : 32 ≤ i:=by om
    have hlo0 : lo.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by dc) hge))
    have h64 : i-32<64:=by om
    simp [h,hlo0,h64]
private theorem bv_shl32 (x : Nat) : W6 x <<< 32 = W6 (x%2^32) <<< 32:=by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat,hi64,decide_true,Bool.true_and]
  by_cases h : i<32
  · simp [h]
  · have h64 : i-32<64:=by om
    have h32 : i-32<32:=by om
    simp only [h,decide_false,Bool.not_false,Bool.true_and,h64,decide_true]; rw [Nat.testBit_mod_two_pow,decide_eq_true h32,Bool.true_and]
private theorem bv_shr32 (x : Nat) (hx : x<2^64) : W6 x >>> 32 = W6 (x/2^32):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,bv_ofNat_toNat_of_lt hx,
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (by dc)))]
private theorem step_one {im : Image} {pc : Word} (h : CodeAt im pc carryCode)
    (s : MachineState) (D k a0 a1 r : Nat)
    (hDpos : 0<D) (hDhi : D ≤ 2^16) (hDne : W6 D ≠ 0#64)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (ha0 : a0<2^64) (ha1 : a1<2^64) (hr : r<D)
    (hp : s.pc=pc+4#64) (h5 : s.getReg .x5=W6 k) (h10 : s.getReg .x10=W6 a0)
    (h11 : s.getReg .x11=W6 a1) (h12 : s.getReg .x12=W6 r) (h13 : s.getReg .x13=W6 D) :
    let cur:=r*2^32+a1/2^32; let q:=cur/D; let r':=cur%D
    let a1':=(a1%2^32)*2^32+a0/2^32; let a0':=(a0%2^32)*2^32+q
    ∃ t, Steps im s 12 18 t ∧ t.pc=(if k-1 ≠ 0 then pc+4#64 else pc+52#64) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s t ∧ (∀ a,t.getMem a=s.getMem a) ∧
      t.getReg .x5=W6 (k-1) ∧ t.getReg .x10=W6 a0' ∧ t.getReg .x11=W6 a1' ∧
      t.getReg .x12=W6 r' ∧ t.getReg .x13=W6 D:=by
  intro cur q r' a1' a0'
  have hsubA : CodeAt im (pc+4#64) bodyA:=by simpa [bodyA] using CodeAt.sub h 1 5 (by dc)
  have hstA:=symRun_reloc symA indepA hsubA s hp (by simp [Result.obligs,symA.res,Oblig.all])
  set uA:=symA.res.st.toState s (symA.res.pc.eval s + ((pc+4#64)-0x1000#64)) with huA_def
  have huA_pc : uA.pc=pc+24#64:=by simp only [huA_def,SymState.toState_pc,symA.res,E.eval]; exact bv_reloc_off pc 4#64 _ 24#64 rfl
  have hregA : RegsPreserved [.x6,.x12] s uA:=SymState.regsPreserved presA s _
  have hmemA : ∀ a,uA.getMem a=s.getMem a:=SymState.memEq_of_nil memA s _
  have ha1_hi : a1/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le ha1 (by dc))
  have ha0_hi : a0/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le ha0 (by dc))
  have hr32 : r<2^32:=lt_trans (lt_of_lt_of_le hr hDhi) (by dc)
  have hcur_ltD : cur<D*2^32:=by have:=Nat.mul_le_mul_right (2^32) hr; dsimp only [cur]; linarith
  have hcur64 : cur<2^64:=lt_of_lt_of_le hcur_ltD (le_trans (Nat.mul_le_mul_right _ hDhi) (by dc))
  have hD64 : D<2^64:=lt_of_le_of_lt hDhi (by dc)
  have hq32 : q<2^32:=Nat.div_lt_of_lt_mul hcur_ltD
  have hq64 : q<2^64:=lt_trans hq32 (by dc)
  have hr'64 : r'<2^64:=lt_trans (Nat.mod_lt _ hDpos) hD64
  have hcur_bv : (W6 r <<< 32) ||| (W6 a1 >>> 32) = W6 cur:=by
    rw [bv_shr32 a1 ha1,bv_or_pack r (a1/2^32) hr32 ha1_hi]
  have hdiv_bv : rv64_divu (W6 cur) (W6 D)=W6 q:=by
    apply BitVec.eq_of_toNat_eq; rw [rv64_divu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hcur64,bv_ofNat_toNat_of_lt hD64,bv_ofNat_toNat_of_lt hq64]
  have hrem_bv : rv64_remu (W6 cur) (W6 D)=W6 r':=by
    apply BitVec.eq_of_toNat_eq; rw [rv64_remu_toNat _ _ hDne,bv_ofNat_toNat_of_lt hcur64,bv_ofNat_toNat_of_lt hD64,bv_ofNat_toNat_of_lt hr'64]
  have huA6 : uA.getReg .x6=W6 q:=by simp only [huA_def,SymState.toState_getReg,symA.res,RegFile.get,E.eval,BinOp.eval,h11,h12,h13,sh32,hcur_bv,hdiv_bv]
  have huA12 : uA.getReg .x12=W6 r':=by simp only [huA_def,SymState.toState_getReg,symA.res,RegFile.get,E.eval,BinOp.eval,h11,h12,h13,sh32,hcur_bv,hrem_bv]
  have huA5 : uA.getReg .x5=W6 k:=(hregA .x5 (by dc)).trans h5
  have huA10 : uA.getReg .x10=W6 a0:=(hregA .x10 (by dc)).trans h10
  have huA11 : uA.getReg .x11=W6 a1:=(hregA .x11 (by dc)).trans h11
  have huA13 : uA.getReg .x13=W6 D:=(hregA .x13 (by dc)).trans h13
  have hsubB : CodeAt im (pc+24#64) bodyB:=by simpa [bodyB] using CodeAt.sub h 6 6 (by dc)
  have hstB:=symRun_reloc symB indepB hsubB uA huA_pc (by simp [Result.obligs,symB.res,Oblig.all])
  set uB:=symB.res.st.toState uA (symB.res.pc.eval uA + ((pc+24#64)-0x1000#64)) with huB_def
  have huB_pc : uB.pc=pc+48#64:=by simp only [huB_def,SymState.toState_pc,symB.res,E.eval]; exact bv_reloc_off pc 24#64 _ 48#64 rfl
  have hregB : RegsPreserved [.x5,.x7,.x10,.x11] uA uB:=SymState.regsPreserved presB uA _
  have hmemB : ∀ a,uB.getMem a=uA.getMem a:=SymState.memEq_of_nil memB uA _
  have huB5 : uB.getReg .x5=W6 (k-1):=by
    simp only [huB_def,SymState.toState_getReg,symB.res,RegFile.get,E.eval,BinOp.eval,huA5]
    apply BitVec.eq_of_toNat_eq
    have hk_c : k=1 ∨ k=2 ∨ k=3 ∨ k=4:=by om
    rcases hk_c with rfl | rfl | rfl | rfl <;> dc
  have huB11 : uB.getReg .x11=W6 a1':=by
    simp only [huB_def,SymState.toState_getReg,symB.res,RegFile.get,E.eval,BinOp.eval,huA10,huA11,sh32]
    rw [bv_shl32 a1,bv_shr32 a0 ha0,bv_or_pack (a1%2^32) (a0/2^32) (Nat.mod_lt _ (by dc)) ha0_hi]
  have huB10 : uB.getReg .x10=W6 a0':=by
    simp only [huB_def,SymState.toState_getReg,symB.res,RegFile.get,E.eval,BinOp.eval,huA10,huA6,sh32]
    rw [bv_shl32 a0,bv_or_pack (a0%2^32) q (Nat.mod_lt _ (by dc)) hq32]
  have huB12 : uB.getReg .x12=W6 r':=(hregB .x12 (by dc)).trans huA12
  have huB13 : uB.getReg .x13=W6 D:=(hregB .x13 (by dc)).trans huA13
  have hsubBne : CodeAt im (pc+48#64) bneC:=by simpa [bneC] using CodeAt.sub h 12 1 (by dc)
  have hstBne:=symRun_reloc symBne indepBne hsubBne uB huB_pc (by simp [Result.obligs,symBne.res,Oblig.all])
  set t:=symBne.res.st.toState uB (symBne.res.pc.eval uB + ((pc+48#64)-0x1000#64)) with ht_def
  have hregC : RegsPreserved [] uB t:=SymState.regsPreserved presBne uB _
  have hmemC : ∀ a,t.getMem a=uB.getMem a:=SymState.memEq_of_nil memBne uB _
  have ht_pc : t.pc=(if k-1 ≠ 0 then pc+4#64 else pc+52#64):=by
    have hk_c : k=1 ∨ k=2 ∨ k=3 ∨ k=4:=by om
    rcases hk_c with rfl | rfl | rfl | rfl
    · simp only [ht_def,SymState.toState_pc,symBne.res,E.eval,CmpOp.eval,huB5]
      exact bv_reloc_off pc 48#64 _ 52#64 rfl
    all_goals
      simp only [ht_def,SymState.toState_pc,symBne.res,E.eval,CmpOp.eval,huB5]
      exact bv_reloc_off pc 48#64 _ 4#64 rfl
  have hregAll : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12] s t:=
    (hregA.trans hregB (by dc) (by dc)).trans hregC (fun _ hx => hx) (by dc)
  have hst : Steps im s 12 18 t:=
    Steps.of_eq ((hstA.trans hstB).trans hstBne) (by simp [symA.res,symB.res,symBne.res]) (by simp [symA.res,symB.res,symBne.res])
  refine ⟨t,hst,ht_pc,hregAll,fun a => (hmemC a).trans ((hmemB a).trans (hmemA a)),
    (hregC .x5 (by dc)).trans huB5,(hregC .x10 (by dc)).trans huB10,(hregC .x11 (by dc)).trans huB11,
    (hregC .x12 (by dc)).trans huB12,(hregC .x13 (by dc)).trans huB13⟩
private theorem div4_math (nd : Node) (D : Nat) (hDlo : 2 ≤ D) (hDhi : D ≤ 2^16) :
    let lo:=(nodeLo0 nd).toNat; let hi:=(nodeLo1 nd).toNat; let b:=nodeHiBit nd
    let c3:=b*2^32+hi/2^32; let q3:=c3/D; let r3:=c3%D
    let c2:=r3*2^32+hi%2^32; let q2:=c2/D; let r2:=c2%D
    let c1:=r2*2^32+lo/2^32; let q1:=c1/D; let r1:=c1%D
    let c0:=r1*2^32+lo%2^32; let q0:=c0/D; let r0:=c0%D
    q3<2^32 ∧ q2<2^32 ∧ q1<2^32 ∧ q0<2^32 ∧
    q2*2^32+q1<2^64 ∧ q1*2^32+q0<2^64 ∧ q3*2^32+q2<2^64 ∧
    (q3*2^32+q2)*2^64+(q1*2^32+q0)=nd.toNat/D ∧ r0=nd.toNat%D:=by
  intro lo hi b c3 q3 r3 c2 q2 r2 c1 q1 r1 c0 q0 r0
  have hDpos : 0<D:=by om
  obtain ⟨hnd,hb⟩:=node_toNat_parts nd
  have hbD : b<D:=lt_of_lt_of_le hb hDlo
  have hlo64 : lo<2^64:=(nodeLo0 nd).isLt
  have hhi64 : hi<2^64:=(nodeLo1 nd).isLt
  have hhi_div : hi/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hhi64 (by dc))
  have hlo_div : lo/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo64 (by dc))
  have hhi_mod : hi%2^32<2^32:=Nat.mod_lt _ (by dc)
  have hlo_mod : lo%2^32<2^32:=Nat.mod_lt _ (by dc)
  have hr3 : r3<D:=Nat.mod_lt _ hDpos; have hr2 : r2<D:=Nat.mod_lt _ hDpos
  have hr1 : r1<D:=Nat.mod_lt _ hDpos; have hr0 : r0<D:=Nat.mod_lt _ hDpos
  have hc3D : c3<D*2^32:=by have:=Nat.mul_le_mul_right (2^32) hbD; dsimp only [c3]; linarith
  have hc2D : c2<D*2^32:=by have:=Nat.mul_le_mul_right (2^32) hr3; dsimp only [c2]; linarith
  have hc1D : c1<D*2^32:=by have:=Nat.mul_le_mul_right (2^32) hr2; dsimp only [c1]; linarith
  have hc0D : c0<D*2^32:=by have:=Nat.mul_le_mul_right (2^32) hr1; dsimp only [c0]; linarith
  have hq3 : q3<2^32:=Nat.div_lt_of_lt_mul hc3D; have hq2 : q2<2^32:=Nat.div_lt_of_lt_mul hc2D
  have hq1 : q1<2^32:=Nat.div_lt_of_lt_mul hc1D; have hq0 : q0<2^32:=Nat.div_lt_of_lt_mul hc0D
  have hd3 : D*q3+r3=c3:=Nat.div_add_mod c3 D; have hd2 : D*q2+r2=c2:=Nat.div_add_mod c2 D
  have hd1 : D*q1+r1=c1:=Nat.div_add_mod c1 D; have hd0 : D*q0+r0=c0:=Nat.div_add_mod c0 D
  have hhi_s : hi=(hi/2^32)*2^32+hi%2^32:=by linarith [Nat.div_add_mod hi (2^32)]
  have hlo_s : lo=(lo/2^32)*2^32+lo%2^32:=by linarith [Nat.div_add_mod lo (2^32)]
  have hN : nd.toNat=D*((q3*2^32+q2)*2^64+(q1*2^32+q0))+r0:=by
    have p1 : (2:Nat)^32*2^96=2^128:=by dc
    have p2 : (2:Nat)^32*2^64=2^96:=by dc
    have p3 : (2:Nat)^32*2^32=2^64:=by dc
    have hsplit : nd.toNat=c3*2^96+(hi%2^32)*2^64+(lo/2^32)*2^32+lo%2^32:=by rw [hnd]; dsimp only [c3,b] at *; linarith
    have hs3 : c3*2^96+(hi%2^32)*2^64=D*(q3*2^96)+c2*2^64:=by dsimp only [c2]; linarith
    have hs2 : c2*2^64+(lo/2^32)*2^32=D*(q2*2^64)+c1*2^32:=by dsimp only [c1]; linarith
    have hs1 : c1*2^32+lo%2^32=D*(q1*2^32)+c0:=by dsimp only [c0]; linarith
    linarith
  refine ⟨hq3,hq2,hq1,hq0,pack_lt _ _ hq2 hq1,pack_lt _ _ hq1 hq0,pack_lt _ _ hq3 hq2,?_,?_⟩
  · rw [hN,Nat.mul_add_div hDpos,Nat.div_eq_of_lt hr0,Nat.add_zero]
  · rw [hN,Nat.mul_add_mod,Nat.mod_eq_of_lt hr0]
end RvsCarry
theorem carry_run {im : Image} {pc : Word} (h : CodeAt im pc carryCode)
    (s : MachineState) (nd : Node) (l : Nat) (hl : l<4) (hp : s.pc=pc)
    (lo : s.getReg .x10=nodeLo0 nd) (hi : s.getReg .x11=nodeLo1 nd)
    (bit : s.getReg .x12=W6 (nodeHiBit nd)) (d : s.getReg .x13=W6 (htCarryT l)) :
    ∃ t k c, k ≤ 512 ∧ c ≤ 512 ∧ Steps im s k c t ∧ Ret s t callerClob [] ∧
      t.getReg .x10=W6 (auth0Strip l nd).1 ∧ t.getReg .x11=W6 ((auth0Strip l nd).1/2^64) ∧ t.getReg .x12=W6 (auth0Strip l nd).2:=by
  open RvsCarry in
  have ⟨hDlo,hDhi⟩:=htCarryT_bounds l hl
  set D:=htCarryT l with hD_def
  have hDpos : 0<D:=by om
  have hD64 : D<2^64:=lt_of_le_of_lt hDhi (by dc)
  have hDne : W6 D ≠ 0#64:=by intro h0; have:=congrArg BitVec.toNat h0; rw [bv_ofNat_toNat_of_lt hD64] at this; simp at this; om
  obtain ⟨_,hb⟩:=node_toNat_parts nd
  have hbD : nodeHiBit nd<D:=lt_of_lt_of_le hb hDlo
  set loN:=(nodeLo0 nd).toNat; set hiN:=(nodeLo1 nd).toNat
  have hlo64 : loN<2^64:=(nodeLo0 nd).isLt; have hhi64 : hiN<2^64:=(nodeLo1 nd).isLt
  have hlo_eq : nodeLo0 nd=W6 loN:=by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt hlo64]
  have hhi_eq : nodeLo1 nd=W6 hiN:=by apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt hhi64]
  obtain ⟨hq3,hq2,hq1,hq0,h21,h10,h32,hQ,hR⟩:=div4_math nd D hDlo hDhi
  set c3:=nodeHiBit nd*2^32+hiN/2^32; set q3:=c3/D; set r3:=c3%D
  set a1_1:=(hiN%2^32)*2^32+loN/2^32; set a0_1:=(loN%2^32)*2^32+q3
  set c2:=r3*2^32+hiN%2^32; set q2:=c2/D; set r2:=c2%D
  set a1_2:=(loN/2^32)*2^32+loN%2^32; set a0_2:=q3*2^32+q2
  set c1:=r2*2^32+loN/2^32; set q1:=c1/D; set r1:=c1%D
  set a1_3:=(loN%2^32)*2^32+q3; set a0_3:=q2*2^32+q1
  set c0:=r1*2^32+loN%2^32; set q0:=c0/D; set r0:=c0%D
  have hhi_div : hiN/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hhi64 (by dc))
  have hlo_div : loN/2^32<2^32:=Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo64 (by dc))
  have hhi_mod : hiN%2^32<2^32:=Nat.mod_lt _ (by dc)
  have hlo_mod : loN%2^32<2^32:=Nat.mod_lt _ (by dc)
  have hsubI : CodeAt im pc initC:=by simpa [initC] using CodeAt.sub h 0 1 (by dc)
  have hstI:=symRun_reloc symInit indepInit hsubI s hp (by simp [Result.obligs,symInit.res,Oblig.all])
  set u0:=symInit.res.st.toState s (symInit.res.pc.eval s + (pc-0x1000#64)) with hu0_def
  have hu0_pc : u0.pc=pc+4#64:=by simp only [hu0_def,SymState.toState_pc,symInit.res,E.eval]; exact bv_reloc_pc0 pc 4#64
  have hregI : RegsPreserved [.x5] s u0:=SymState.regsPreserved presInit s _
  have hmemI : ∀ a,u0.getMem a=s.getMem a:=SymState.memEq_of_nil memInit s _
  obtain ⟨u1,hst1,hu1_pc,hreg1,hmem1,hu1_5,hu1_10,hu1_11,hu1_12,hu1_13⟩:=
    step_one h u0 D 4 loN hiN (nodeHiBit nd) hDpos hDhi hDne (by dc) (by dc) hlo64 hhi64 hbD
      hu0_pc rfl ((hregI .x10 (by dc)).trans (lo.trans hlo_eq))
      ((hregI .x11 (by dc)).trans (hi.trans hhi_eq)) ((hregI .x12 (by dc)).trans bit) ((hregI .x13 (by dc)).trans d)
  rw [if_pos (by dc)] at hu1_pc
  have hd_a1_1 : a1_1/2^32=hiN%2^32:=pack_div _ _ _ (Nat.two_pow_pos 32) hlo_div
  have hm_a1_1 : a1_1%2^32=loN/2^32:=pack_mod _ _ _ hlo_div
  have hd_a0_1 : a0_1/2^32=loN%2^32:=pack_div _ _ _ (Nat.two_pow_pos 32) hq3
  have hm_a0_1 : a0_1%2^32=q3:=pack_mod _ _ _ hq3
  obtain ⟨u2,hst2,hu2_pc,hreg2,hmem2,hu2_5,hu2_10,hu2_11,hu2_12,hu2_13⟩:=
    step_one h u1 D 3 a0_1 a1_1 r3 hDpos hDhi hDne (by dc) (by dc) (pack_lt _ _ hlo_mod hq3) (pack_lt _ _ hhi_mod hlo_div) (Nat.mod_lt _ hDpos)
      hu1_pc hu1_5 hu1_10 hu1_11 hu1_12 hu1_13
  rw [if_pos (by dc)] at hu2_pc
  simp only [hd_a1_1,hm_a1_1,hd_a0_1,hm_a0_1] at hu2_10 hu2_11 hu2_12
  have hd_a1_2 : a1_2/2^32=loN/2^32:=pack_div _ _ _ (Nat.two_pow_pos 32) hlo_mod
  have hm_a1_2 : a1_2%2^32=loN%2^32:=pack_mod _ _ _ hlo_mod
  have hd_a0_2 : a0_2/2^32=q3:=pack_div _ _ _ (Nat.two_pow_pos 32) hq2
  have hm_a0_2 : a0_2%2^32=q2:=pack_mod _ _ _ hq2
  obtain ⟨u3,hst3,hu3_pc,hreg3,hmem3,hu3_5,hu3_10,hu3_11,hu3_12,hu3_13⟩:=
    step_one h u2 D 2 a0_2 a1_2 r2 hDpos hDhi hDne (by dc) (by dc) h32 (pack_lt _ _ hlo_div hlo_mod) (Nat.mod_lt _ hDpos)
      hu2_pc hu2_5 hu2_10 hu2_11 hu2_12 hu2_13
  rw [if_pos (by dc)] at hu3_pc
  simp only [hd_a1_2,hm_a1_2,hd_a0_2,hm_a0_2] at hu3_10 hu3_11 hu3_12
  have hd_a1_3 : a1_3/2^32=loN%2^32:=pack_div _ _ _ (Nat.two_pow_pos 32) hq3
  have hm_a1_3 : a1_3%2^32=q3:=pack_mod _ _ _ hq3
  have hd_a0_3 : a0_3/2^32=q2:=pack_div _ _ _ (Nat.two_pow_pos 32) hq1
  have hm_a0_3 : a0_3%2^32=q1:=pack_mod _ _ _ hq1
  obtain ⟨u4,hst4,hu4_pc,hreg4,hmem4,_,hu4_10,hu4_11,hu4_12,_⟩:=
    step_one h u3 D 1 a0_3 a1_3 r1 hDpos hDhi hDne (by dc) (by dc) h21 (pack_lt _ _ hlo_mod hq3) (Nat.mod_lt _ hDpos)
      hu3_pc hu3_5 hu3_10 hu3_11 hu3_12 hu3_13
  rw [if_neg (by dc)] at hu4_pc
  simp only [hd_a1_3,hm_a1_3,hd_a0_3,hm_a0_3] at hu4_10 hu4_11 hu4_12
  have hret:=Steps.of_ret h 13 rfl u4 hu4_pc
  have hregA : RegsPreserved callerClob s u4:=
    (((hregI.trans hreg1 (by dc) (by dc)).trans hreg2 (fun _ hx => hx) (by dc)).trans hreg3 (fun _ hx => hx) (by dc)).trans hreg4 (fun _ hx => hx) (by dc)
  have hx1 : u4.getReg .x1=s.getReg .x1:=
    (hreg4 .x1 (by dc)).trans ((hreg3 .x1 (by dc)).trans ((hreg2 .x1 (by dc)).trans ((hreg1 .x1 (by dc)).trans (hregI .x1 (by dc)))))
  have hsteps : Steps im s 50 74 (u4.setPC (u4.getReg .x1 &&& ~~~1#64)):=
    Steps.of_eq (((((hstI.trans hst1).trans hst2).trans hst3).trans hst4).trans hret) (by simp [symInit.res]) (by simp [symInit.res])
  have hx10 : u4.getReg .x10=W6 (auth0Strip l nd).1:=by
    rw [hu4_10]; simp only [auth0Strip,← hD_def,← hQ]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt h10,BitVec.toNat_ofNat,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h10]
  have hx11 : u4.getReg .x11=W6 ((auth0Strip l nd).1/2^64):=by
    rw [hu4_11]; simp only [auth0Strip,← hD_def,← hQ]
    rw [pack_div a0_2 (q1*2^32+q0) (2^64) (Nat.two_pow_pos 64) h10]
  have hx12 : u4.getReg .x12=W6 (auth0Strip l nd).2:=by
    rw [hu4_12]; simp only [auth0Strip,← hD_def,← hR]; rfl
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64),50,74,by dc,by dc,hsteps,
    ⟨by change u4.getReg .x1 &&& ~~~1#64=s.getReg .x1 &&& ~~~1#64; rw [hx1],
     fun r hr => by rw [MachineState.getReg_setPC]; exact hregA r hr,
     fun a _ => by rw [MachineState.getMem_setPC,hmem4,hmem3,hmem2,hmem1,hmemI]⟩,
    by rw [MachineState.getReg_setPC]; exact hx10,
    by rw [MachineState.getReg_setPC]; exact hx11,
    by rw [MachineState.getReg_setPC]; exact hx12⟩
end ShrincsGolfCandidate.S2769.Machine
