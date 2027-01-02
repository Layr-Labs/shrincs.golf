-- SPDX-License-Identifier: Apache-2.0
-- Direct radix splits on the valid side field. A single branch retains the next loop's PC.
import ShrincsGolfCandidate.CamusA156.Scheme.Decode.RvBranch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option exponentiation.threshold 23000
namespace Alternative2739
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.CodecMachine A156.LinkedDecode A156.LinkedDecode.Fetch A156.LinkedDecode.Branch
open R1R2.Wire
namespace A156.LinkedDecode.Header
def headerSlice : List (BitVec 32):=[
 0xffc62283#32,0x00062303#32,0x01d2d29b#32,0x00331313#32,0x005362b3#32,0x0058a023#32,0x00460613#32,0x00488893#32,
 0xff0610e3#32,0x00000613#32,0x00060663#32,0x00000013#32,0x00000013#32,0x0a810813#32,0x000038b7#32,0x94c8889b#32,
 0x00fbd2b7#32,0x7282b283#32,0x2e5c4337#32,0xae130313#32,0x96649e37#32,0xcaae0e13#32,0x020e1e13#32,0x00007eb7#32,
 0xcf1e8e93#32,0x00003f37#32,0x10ef0f1b#32,0x0a700f93#32,0x00410413#32,0x39a2b4b7#32,0x39c48493#32,0x02049493#32,
 0x02a00913#32,0x00000993#32,0x0068da13#32,0xffca7a13#32,0x01480a33#32,0x000a6a83#32,0x02099993#32,0x0159e9b3#32,
 0x0259bab3#32,0x01cada93#32,0x026a8b33#32,0x015a2023#32,0xffca0a13#32,0x416989b3#32,0xfd0a1ee3#32,0x02099a13#32,
 0x03ca3ab3#32,0x02eadb13#32,0x03db0bb3#32,0x417989bb#32,0x00261b93#32,0x03099c13#32,0x030c5c13#32,0x03ec0c33#32,
 0x015c5c13#32,0x03fc0cb3#32,0x419989bb#32,0x01740bb3#32,0x013b8023#32,0x018b80a3#32,0x002a9a93#32,0x030ad993#32,
 0x03e989b3#32,0x0159d993#32,0x03f989b3#32,0x413b09bb#32,0x013b8123#32,0x029a39b3#32,0x0349d993#32,0x013b81a3#32,
 0x00160613#32,0xf1488893#32,0xf5261ee3#32,0x0ac16803#32,0x0b016883#32,0x02089893#32,0x0108e833#32,0x0ab14883#32,
 0x03f80833#32,0x01180833#32,0x5d86b283#32,0x00100613#32,0x4502e263#32,0x00800e13#32,0x03c878b3#32,0x03c85633#32,
 0x23168a23#32,0x00700e13#32,0x03c678b3#32,0x03c65633#32,0x23168aa3#32,0x00800e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168b23#32,0x00b00e13#32,0x03c678b3#32,0x03c65633#32,0x23168ba3#32,0x01900e13#32,0x03c678b3#32,0x03c65633#32,
 0x23168c23#32,0x4e300e13#32,0x03c65eb3#32,0x0ce00e13#32,0x03cef333#32,0x03cedeb3#32,0x0c700e13#32,0x03cef2b3#32,
 0x03cedeb3#32,0x0ce00e13#32,0x03cef8b3#32,0x0e000463#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,
 0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x00000013#32,0x21068e13#32,0x08710e93#32,0x6a538393#32,
 0x000ecf03#32,0x01ee0023#32,0x001e0e13#32,0x001e8e93#32,0xfe7e18e3#32
]
theorem headerSlice_length : headerSlice.length=181:=rfl
class HasHeader (im : Image) : Prop where
  here : CodeAt im 0x3544#64 headerSlice
variable {verifyImage : Image} [slice : HasHeader verifyImage]
include slice
theorem codeAt_sub (off len : Nat) (h : off + len ≤ 181) :
  CodeAt verifyImage (word (0x3544 + 4 * off)) ((headerSlice.drop off).take len):=by
 have hlen : ((headerSlice.drop off).take len).length=len:=by
  simp [headerSlice_length]; omega
 have hpc : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
 refine ⟨by rw [hpc]; omega,by rw [hpc]; omega,by rw [hpc,hlen]; omega,?_⟩
 have hdiv : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc]; omega
 rw [hdiv]
 have hpref : headerSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have hdrop : verifyImage.code.drop (2385 + off)=headerSlice.drop off ++ rest:=by
  rw [← List.drop_drop,← hrest,List.drop_append_of_le_length (by rw [headerSlice_length]; omega)]
 rw [hdrop]
 have htake : (headerSlice.drop off).take len <+: headerSlice.drop off:=List.take_prefix _ _
 exact htake.trans (List.prefix_append _ _)
theorem verifyImage_code_at (off : Nat) (hoff : off < 181) :
  verifyImage.code[2385 + off]? = headerSlice[off]? := by
 have hpref : headerSlice <+: verifyImage.code.drop 2385:=slice.here.2.2.2
 obtain ⟨rest,hrest⟩:=hpref
 have h1 : verifyImage.code[2385 + off]? = (verifyImage.code.drop 2385)[off]? := by
  rw [List.getElem?_drop]
 rw [h1,← hrest,List.getElem?_append_left (by rw [headerSlice_length]; omega)]
theorem step_header {s t : MachineState} {off : Nat} {w : BitVec 32} {m : Micro} {c : Nat}
    (hoff : off < 181)
    (hpc : s.pc=word (0x3544 + 4 * off))
    (hw : headerSlice[off]? = some w)
    (hdec : (decodeInstruction w).bind (fun i =>
      (classify i).map (fun m' => (m', instructionCycles i))) = some (m, c))
    (hm : m.exec s=some t) :
    Steps verifyImage s 1 c t:=by
  have hpc_nat : (word (0x3544 + 4 * off)).toNat=0x3544 + 4 * off:=word_toNat (by omega)
  apply step_word hpc (by rw [hpc_nat]; omega) (by rw [hpc_nat]; omega) _ hdec hm
  have hidx : ((word (0x3544 + 4 * off)).toNat - 0x1000) / 4=2385 + off:=by rw [hpc_nat]; omega
  rw [hidx,verifyImage_code_at (verifyImage:=verifyImage) off hoff,hw]

omit slice in
private theorem word_div {x d : Nat} (hx : x < 2^64) (hd : d < 2^64) (hp : 0 < d) :
    rv64_divu (word x) (word d)=word (x / d) := by
  have hn : word d ≠ 0#64 := word_ne_of_ne hd (by decide : 0 < 2^64) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu,if_neg (show ¬ (word d == 0#64) = true by simpa using hn),BitVec.toNat_udiv,word_toNat hx,word_toNat hd,
      word_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self x d) hx)]
omit slice in
private theorem word_rem {x d : Nat} (hx : x < 2^64) (hd : d < 2^64) (hp : 0 < d) :
    rv64_remu (word x) (word d)=word (x % d) := by
  have hn : word d ≠ 0#64 := word_ne_of_ne hd (by decide : 0 < 2^64) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu,if_neg (show ¬ (word d == 0#64) = true by simpa using hn),BitVec.toNat_umod,word_toNat hx,word_toNat hd,
      word_toNat (Nat.lt_trans (Nat.mod_lt _ hp) hd)]
private theorem stage5_iter {s : MachineState} {digs : Nat→ Nat} {i : Nat} (hi : i < 36)
    (hpc : s.pc=0x3804#64)
    (ht3 : s.getReg .x28=word (0xfbd2d0 + i))
    (ht4 : s.getReg .x29=word (0xfbc137 + i))
    (ht2 : s.getReg .x7=word 0xfbd2f4)
    (hsrc : (s.getByte (word (0xfbc137 + i))).toNat=digs (131 + i))
    (hdig_lt : digs (131 + i) < 256) :
    ∃ t : MachineState,Steps verifyImage s 5 5 t ∧
      t.pc=(if i + 1 < 36 then 0x3804#64 else 0x3818#64) ∧
      t.getReg .x28=word (0xfbd2d0 + (i + 1)) ∧
      t.getReg .x29=word (0xfbc137 + (i + 1)) ∧
      (∀ r ∉ ([.x28,.x29,.x30] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2d0 0xfbd2f8 s t ∧
      t.getByte (word (0xfbd2d0 + i))=BitVec.ofNat 8 (digs (131 + i)) ∧
      (∀ a,a ≠ word (0xfbd2d0 + i)→ t.getByte a=s.getByte a):=by
  have hb_eq : s.getByte (word (0xfbc137 + i))=BitVec.ofNat 8 (digs (131 + i)):=by
    apply BitVec.eq_of_toNat_eq
    rw [hsrc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hdig_lt]
  let u1:=(s.setReg .x30 ((BitVec.ofNat 8 (digs (131 + i))).zeroExtend 64)).setPC 0x3808#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=176) (m := .load .bu .x30 .x29 0#64) (c:=1) (by decide) hpc rfl rfl ?_
    have ha : word (0xfbc137 + i) + 0#64=word (0xfbc137 + i):=by simp
    have hv : accessValid (word (0xfbc137 + i)) 1=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    simp only [Micro.exec,LoadKind.width,LoadKind.read,ht4,ha,hv,↓reduceIte,hb_eq,hpc,u1]; rfl
  let u2:=(u1.setByte (word (0xfbd2d0 + i)) (BitVec.ofNat 8 (digs (131 + i)))).setPC 0x380c#64
  have st2 : Steps verifyImage u1 1 1 u2:=by
    refine step_header (off:=177) (m := .store .b .x28 .x30 0#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u1.getReg .x28=word (0xfbd2d0 + i):=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht3
    have hr30 : u1.getReg .x30=(BitVec.ofNat 8 (digs (131 + i))).zeroExtend 64:=by
      simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have ha : word (0xfbd2d0 + i) + 0#64=word (0xfbd2d0 + i):=by simp
    have hv : accessValid (word (0xfbd2d0 + i)) 1=true :=
      accessValid_word (by unfold MEMORY_BYTES; omega) (by omega)
    have htr8 : ((BitVec.ofNat 8 (digs (131 + i))).zeroExtend 64).truncate 8 =
        BitVec.ofNat 8 (digs (131 + i)):=by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate,BitVec.zeroExtend,Nat.mod_eq_of_lt hdig_lt]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr28,hr30,ha,hv,↓reduceIte,htr8,u2]; rfl
  let u3:=(u2.setReg .x28 (word (0xfbd2d0 + (i + 1)))).setPC 0x3810#64
  have st3 : Steps verifyImage u2 1 1 u3:=by
    refine step_header (off:=178) (m := .alu .x28 .add (.reg .x28) (.imm 1#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u2.getReg .x28=word (0xfbd2d0 + i):=by
      simp only [u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht3
    have hadd : word (0xfbd2d0 + i) + 1#64=word (0xfbd2d0 + (i + 1)):=by
      simpa [word,Nat.add_assoc] using word_add_eq (a:=0xfbd2d0 + i) (b:=1) (by omega) (by decide) (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr28,hadd,u3]; rfl
  let u4:=(u3.setReg .x29 (word (0xfbc137 + (i + 1)))).setPC 0x3814#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=179) (m := .alu .x29 .add (.reg .x29) (.imm 1#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr29 : u3.getReg .x29=word (0xfbc137 + i):=by
      simp only [u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht4
    have hadd : word (0xfbc137 + i) + 1#64=word (0xfbc137 + (i + 1)):=by
      simpa [word,Nat.add_assoc] using word_add_eq (a:=0xfbc137 + i) (b:=1) (by omega) (by decide) (by omega)
    simp only [Micro.exec,BinOp.eval,Src.eval,hr29,hadd,u4]; rfl
  let nextPc : Word:=if i + 1 < 36 then 0x3804#64 else 0x3818#64
  let u5:=u4.setPC nextPc
  have st5 : Steps verifyImage u4 1 1 u5:=by
    refine step_header (off:=180) (m := .branch .ne .x28 .x7 (-16#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr28 : u4.getReg .x28=word (0xfbd2d0 + (i + 1)):=by
      simp only [u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
    have hr7 : u4.getReg .x7=word 0xfbd2f4:=by
      simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ite,reduceCtorEq,↓reduceIte]; exact ht2
    have hcmp : (word (0xfbd2d0 + (i + 1)) != word 0xfbd2f4)=decide (i + 1 < 36):=by
      by_cases hlt : i + 1 < 36
      · have hne := word_ne_of_ne (by omega) (by decide) (show 0xfbd2d0 + (i + 1) ≠ 0xfbd2f4 by omega)
        simp [hlt,hne]
      · have heq : 0xfbd2d0 + (i + 1) = 0xfbd2f4 := by omega
        simp [heq,hlt]
    have hpc4 : u4.pc=0x3814#64:=rfl
    simp only [Micro.exec,CmpOp.eval,hr28,hr7,hcmp,hpc4]
    by_cases hlt : i + 1 < 36
    · simp only [hlt,decide_true,↓reduceIte,nextPc,u5]; rfl
    · simp only [hlt,decide_false,Bool.false_eq_true,↓reduceIte,nextPc,u5]; rfl
  have hsteps : Steps verifyImage s 5 5 u5 :=
    Steps.of_eq (st1.trans (st2.trans (st3.trans (st4.trans st5)))) rfl rfl
  have hpres : ∀ r ∉ ([.x28,.x29,.x30] : List Reg),u5.getReg r=s.getReg r:=by
    intro r hr
    have h28 : r ≠ .x28:=fun h=>hr (by simp [h])
    have h29 : r ≠ .x29:=fun h=>hr (by simp [h])
    have h30 : r ≠ .x30:=fun h=>hr (by simp [h])
    simp only [u5,u4,u3,u2,u1,getReg_setPC,getReg_setByte,
      getReg_setReg_ne _ (Ne.symm h28),getReg_setReg_ne _ (Ne.symm h29),getReg_setReg_ne _ (Ne.symm h30)]
  have hout : Outside 0xfbd2d0 0xfbd2f8 s u5 :=
    Outside.setByte_self (by decide) (by decide) u1
      (by rw [word_toNat (by omega)]; omega) (by rw [word_toNat (by omega)]; omega) _
  exact ⟨u5,hsteps,rfl,
    by simp only [u5,u4,u3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    by simp only [u5,u4,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte],
    hpres,hout,getByte_setByte_eq _ _ _,
    fun a hne=>getByte_setByte_ne _ (Ne.symm hne) _⟩
private theorem stage5_loop {s : MachineState} {digs : Nat→ Nat}
    (hpc : s.pc=0x3804#64)
    (ht3 : s.getReg .x28=word 0xfbd2d0)
    (ht4 : s.getReg .x29=word 0xfbc137)
    (ht2 : s.getReg .x7=word 0xfbd2f4)
    (hsrc : ∀ i < 36,(s.getByte (word (0xfbc137 + i))).toNat=digs (131 + i))
    (hdig_lt : ∀ i < 36,digs (131 + i) < 256) :
    ∀ k ≤ 36,
    ∃ t : MachineState,Steps verifyImage s (5 * k) (5 * k) t ∧
      t.pc=(if k < 36 then 0x3804#64 else 0x3818#64) ∧
      t.getReg .x28=word (0xfbd2d0 + k) ∧
      t.getReg .x29=word (0xfbc137 + k) ∧
      (∀ r ∉ ([.x28,.x29,.x30] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2d0 0xfbd2f8 s t ∧
      (∀ i < k,t.getByte (word (0xfbd2d0 + i))=BitVec.ofNat 8 (digs (131 + i))) ∧
      (∀ a : Nat,a < 0xfbd2d0∨0xfbd2f4 ≤ a→ a < 2 ^ 64→ t.getByte (word a)=s.getByte (word a)):=by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by simpa using hpc, ht3, ht4, fun _ _ => rfl, Outside.refl _ _ s,
      fun _ h=>absurd h (Nat.not_lt_zero _),fun _ _ _=>rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨m,hsm,hmpc,hmt3,hmt4,hmpres,hmout,hmmat,hmother⟩:=ih (by omega)
    have hk36 : k < 36:=by omega
    rw [if_pos hk36] at hmpc
    have hmsrc : (m.getByte (word (0xfbc137 + k))).toNat=digs (131 + k):=by
      rw [hmother (0xfbc137 + k) (Or.inl (by omega)) (by omega)]
      exact hsrc k hk36
    obtain ⟨t,hmt,htpc,htt3,htt4,htpres,htout,htnew,htother⟩ :=
      stage5_iter (verifyImage:=verifyImage) hk36 hmpc hmt3 hmt4 ((hmpres .x7 (by decide)).trans ht2) hmsrc (hdig_lt k hk36)
    refine ⟨t, Steps.trans_eq hsm hmt (by omega) (by omega), htpc, htt3, htt4,
      fun r hr=>(htpres r hr).trans (hmpres r hr),
      Outside.trans hmout htout,?_,?_⟩
    · intro i hi
      by_cases hik : i < k
      · rw [htother _ (word_ne_of_ne (by omega) (by omega) (by omega))]
        exact hmmat i hik
      · have hik_eq : i = k := by omega
        subst hik_eq; exact htnew
    · intro a ha ha64
      rw [htother _ (word_ne_of_ne ha64 (by omega) (by omega))]
      exact hmother a ha ha64


private theorem nonce0 {s : MachineState} {q : Nat}
    (hpc : s.pc=0x3698#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (hx : s.getReg .x16=word q) (hq : q < 2^64) :
    ∃ t : MachineState,Steps verifyImage s 4 10 t ∧
      t.pc=0x36a8#64 ∧
      t.getReg .x12=word (q / 8) ∧
      (∀ r ∉ ([.x12,.x17,.x28] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2f0 0xfbd300 s t ∧
      t.getByte (word 0xfbd2f4)=BitVec.ofNat 8 (q % 8) ∧
      (∀ a, a ≠ word 0xfbd2f4 → t.getByte a=s.getByte a):=by
  let u1:=(s.setReg .x28 (word 8)).setPC 0x369c#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=85) (m:=.alu .x28 .add (.reg .x0) (.imm 8#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hpc,show s.getReg .x0=0#64 from rfl]; rfl
  let u2:=(u1.setReg .x17 (word (q % 8))).setPC 0x36a0#64
  have st2 : Steps verifyImage u1 1 4 u2:=by
    refine step_header (off:=86) (m:=.alu .x17 .remu (.reg .x16) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u1.getReg .x16=word q:=by simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u1.getReg .x28=word 8 from rfl,word_rem hq (by decide : 8 < 2^64) (by decide)]; rfl
  let u3:=(u2.setReg .x12 (word (q / 8))).setPC 0x36a4#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_header (off:=87) (m:=.alu .x12 .divu (.reg .x16) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u2.getReg .x16=word q:=by simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u2.getReg .x28=word 8 from rfl,word_div hq (by decide : 8 < 2^64) (by decide)]; rfl
  let u4:=(u3.setByte (word 0xfbd2f4) (BitVec.ofNat 8 (q % 8))).setPC 0x36a8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=88) (m:=.store .b .x13 .x17 564#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr : u3.getReg .x13=word 0xfbd0c0:=by simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha3]
    have hb : (word (q % 8)).truncate 8 = BitVec.ofNat 8 (q % 8):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate,BitVec.toNat_setWidth,word_toNat (by omega),BitVec.toNat_ofNat]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,show u3.getReg .x17=word (q % 8) from rfl,
      show accessValid (word 0xfbd0c0 + 564#64) 1=true from by decide,↓reduceIte,hb]; rfl
  refine ⟨u4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl,rfl,rfl,?_,?_,getByte_setByte_eq u3 _ _,
    fun _ hne => getByte_setByte_ne u3 hne.symm _⟩
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ne _ (Ne.symm hr.1),
      getReg_setReg_ne _ (Ne.symm hr.2.1),getReg_setReg_ne _ (Ne.symm hr.2.2.1)]
  · exact Outside.setByte_self (lo:=0xfbd2f0) (hi:=0xfbd300) (a:=word 0xfbd2f4) (by decide) (by decide) u3 (by decide) (by decide) _

private theorem nonce1 {s : MachineState} {q : Nat}
    (hpc : s.pc=0x36a8#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (hx : s.getReg .x12=word q) (hq : q < 2^64) :
    ∃ t : MachineState,Steps verifyImage s 4 10 t ∧
      t.pc=0x36b8#64 ∧
      t.getReg .x12=word (q / 7) ∧
      (∀ r ∉ ([.x12,.x17,.x28] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2f0 0xfbd300 s t ∧
      t.getByte (word 0xfbd2f5)=BitVec.ofNat 8 (q % 7) ∧
      (∀ a, a ≠ word 0xfbd2f5 → t.getByte a=s.getByte a):=by
  let u1:=(s.setReg .x28 (word 7)).setPC 0x36ac#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=89) (m:=.alu .x28 .add (.reg .x0) (.imm 7#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hpc,show s.getReg .x0=0#64 from rfl]; rfl
  let u2:=(u1.setReg .x17 (word (q % 7))).setPC 0x36b0#64
  have st2 : Steps verifyImage u1 1 4 u2:=by
    refine step_header (off:=90) (m:=.alu .x17 .remu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u1.getReg .x12=word q:=by simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u1.getReg .x28=word 7 from rfl,word_rem hq (by decide : 7 < 2^64) (by decide)]; rfl
  let u3:=(u2.setReg .x12 (word (q / 7))).setPC 0x36b4#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_header (off:=91) (m:=.alu .x12 .divu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u2.getReg .x12=word q:=by simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u2.getReg .x28=word 7 from rfl,word_div hq (by decide : 7 < 2^64) (by decide)]; rfl
  let u4:=(u3.setByte (word 0xfbd2f5) (BitVec.ofNat 8 (q % 7))).setPC 0x36b8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=92) (m:=.store .b .x13 .x17 565#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr : u3.getReg .x13=word 0xfbd0c0:=by simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha3]
    have hb : (word (q % 7)).truncate 8 = BitVec.ofNat 8 (q % 7):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate,BitVec.toNat_setWidth,word_toNat (by omega),BitVec.toNat_ofNat]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,show u3.getReg .x17=word (q % 7) from rfl,
      show accessValid (word 0xfbd0c0 + 565#64) 1=true from by decide,↓reduceIte,hb]; rfl
  refine ⟨u4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl,rfl,rfl,?_,?_,getByte_setByte_eq u3 _ _,
    fun _ hne => getByte_setByte_ne u3 hne.symm _⟩
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ne _ (Ne.symm hr.1),
      getReg_setReg_ne _ (Ne.symm hr.2.1),getReg_setReg_ne _ (Ne.symm hr.2.2.1)]
  · exact Outside.setByte_self (lo:=0xfbd2f0) (hi:=0xfbd300) (a:=word 0xfbd2f5) (by decide) (by decide) u3 (by decide) (by decide) _

private theorem nonce2 {s : MachineState} {q : Nat}
    (hpc : s.pc=0x36b8#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (hx : s.getReg .x12=word q) (hq : q < 2^64) :
    ∃ t : MachineState,Steps verifyImage s 4 10 t ∧
      t.pc=0x36c8#64 ∧
      t.getReg .x12=word (q / 8) ∧
      (∀ r ∉ ([.x12,.x17,.x28] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2f0 0xfbd300 s t ∧
      t.getByte (word 0xfbd2f6)=BitVec.ofNat 8 (q % 8) ∧
      (∀ a, a ≠ word 0xfbd2f6 → t.getByte a=s.getByte a):=by
  let u1:=(s.setReg .x28 (word 8)).setPC 0x36bc#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=93) (m:=.alu .x28 .add (.reg .x0) (.imm 8#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hpc,show s.getReg .x0=0#64 from rfl]; rfl
  let u2:=(u1.setReg .x17 (word (q % 8))).setPC 0x36c0#64
  have st2 : Steps verifyImage u1 1 4 u2:=by
    refine step_header (off:=94) (m:=.alu .x17 .remu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u1.getReg .x12=word q:=by simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u1.getReg .x28=word 8 from rfl,word_rem hq (by decide : 8 < 2^64) (by decide)]; rfl
  let u3:=(u2.setReg .x12 (word (q / 8))).setPC 0x36c4#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_header (off:=95) (m:=.alu .x12 .divu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u2.getReg .x12=word q:=by simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u2.getReg .x28=word 8 from rfl,word_div hq (by decide : 8 < 2^64) (by decide)]; rfl
  let u4:=(u3.setByte (word 0xfbd2f6) (BitVec.ofNat 8 (q % 8))).setPC 0x36c8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=96) (m:=.store .b .x13 .x17 566#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr : u3.getReg .x13=word 0xfbd0c0:=by simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha3]
    have hb : (word (q % 8)).truncate 8 = BitVec.ofNat 8 (q % 8):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate,BitVec.toNat_setWidth,word_toNat (by omega),BitVec.toNat_ofNat]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,show u3.getReg .x17=word (q % 8) from rfl,
      show accessValid (word 0xfbd0c0 + 566#64) 1=true from by decide,↓reduceIte,hb]; rfl
  refine ⟨u4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl,rfl,rfl,?_,?_,getByte_setByte_eq u3 _ _,
    fun _ hne => getByte_setByte_ne u3 hne.symm _⟩
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ne _ (Ne.symm hr.1),
      getReg_setReg_ne _ (Ne.symm hr.2.1),getReg_setReg_ne _ (Ne.symm hr.2.2.1)]
  · exact Outside.setByte_self (lo:=0xfbd2f0) (hi:=0xfbd300) (a:=word 0xfbd2f6) (by decide) (by decide) u3 (by decide) (by decide) _

private theorem nonce3 {s : MachineState} {q : Nat}
    (hpc : s.pc=0x36c8#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (hx : s.getReg .x12=word q) (hq : q < 2^64) :
    ∃ t : MachineState,Steps verifyImage s 4 10 t ∧
      t.pc=0x36d8#64 ∧
      t.getReg .x12=word (q / 11) ∧
      (∀ r ∉ ([.x12,.x17,.x28] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2f0 0xfbd300 s t ∧
      t.getByte (word 0xfbd2f7)=BitVec.ofNat 8 (q % 11) ∧
      (∀ a, a ≠ word 0xfbd2f7 → t.getByte a=s.getByte a):=by
  let u1:=(s.setReg .x28 (word 11)).setPC 0x36cc#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=97) (m:=.alu .x28 .add (.reg .x0) (.imm 11#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hpc,show s.getReg .x0=0#64 from rfl]; rfl
  let u2:=(u1.setReg .x17 (word (q % 11))).setPC 0x36d0#64
  have st2 : Steps verifyImage u1 1 4 u2:=by
    refine step_header (off:=98) (m:=.alu .x17 .remu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u1.getReg .x12=word q:=by simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u1.getReg .x28=word 11 from rfl,word_rem hq (by decide : 11 < 2^64) (by decide)]; rfl
  let u3:=(u2.setReg .x12 (word (q / 11))).setPC 0x36d4#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_header (off:=99) (m:=.alu .x12 .divu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u2.getReg .x12=word q:=by simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u2.getReg .x28=word 11 from rfl,word_div hq (by decide : 11 < 2^64) (by decide)]; rfl
  let u4:=(u3.setByte (word 0xfbd2f7) (BitVec.ofNat 8 (q % 11))).setPC 0x36d8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=100) (m:=.store .b .x13 .x17 567#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr : u3.getReg .x13=word 0xfbd0c0:=by simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha3]
    have hb : (word (q % 11)).truncate 8 = BitVec.ofNat 8 (q % 11):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate,BitVec.toNat_setWidth,word_toNat (by omega),BitVec.toNat_ofNat]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,show u3.getReg .x17=word (q % 11) from rfl,
      show accessValid (word 0xfbd0c0 + 567#64) 1=true from by decide,↓reduceIte,hb]; rfl
  refine ⟨u4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl,rfl,rfl,?_,?_,getByte_setByte_eq u3 _ _,
    fun _ hne => getByte_setByte_ne u3 hne.symm _⟩
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ne _ (Ne.symm hr.1),
      getReg_setReg_ne _ (Ne.symm hr.2.1),getReg_setReg_ne _ (Ne.symm hr.2.2.1)]
  · exact Outside.setByte_self (lo:=0xfbd2f0) (hi:=0xfbd300) (a:=word 0xfbd2f7) (by decide) (by decide) u3 (by decide) (by decide) _

private theorem nonce4 {s : MachineState} {q : Nat}
    (hpc : s.pc=0x36d8#64) (ha3 : s.getReg .x13=word 0xfbd0c0)
    (hx : s.getReg .x12=word q) (hq : q < 2^64) :
    ∃ t : MachineState,Steps verifyImage s 4 10 t ∧
      t.pc=0x36e8#64 ∧
      t.getReg .x12=word (q / 25) ∧
      (∀ r ∉ ([.x12,.x17,.x28] : List Reg),t.getReg r=s.getReg r) ∧
      Outside 0xfbd2f0 0xfbd300 s t ∧
      t.getByte (word 0xfbd2f8)=BitVec.ofNat 8 (q % 25) ∧
      (∀ a, a ≠ word 0xfbd2f8 → t.getByte a=s.getByte a):=by
  let u1:=(s.setReg .x28 (word 25)).setPC 0x36dc#64
  have st1 : Steps verifyImage s 1 1 u1:=by
    refine step_header (off:=101) (m:=.alu .x28 .add (.reg .x0) (.imm 25#64)) (c:=1) (by decide) hpc rfl rfl ?_
    simp only [Micro.exec,BinOp.eval,Src.eval,hpc,show s.getReg .x0=0#64 from rfl]; rfl
  let u2:=(u1.setReg .x17 (word (q % 25))).setPC 0x36e0#64
  have st2 : Steps verifyImage u1 1 4 u2:=by
    refine step_header (off:=102) (m:=.alu .x17 .remu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u1.getReg .x12=word q:=by simp only [u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u1.getReg .x28=word 25 from rfl,word_rem hq (by decide : 25 < 2^64) (by decide)]; rfl
  let u3:=(u2.setReg .x12 (word (q / 25))).setPC 0x36e4#64
  have st3 : Steps verifyImage u2 1 4 u3:=by
    refine step_header (off:=103) (m:=.alu .x12 .divu (.reg .x12) (.reg .x28)) (c:=4) (by decide) rfl rfl rfl ?_
    have hr : u2.getReg .x12=word q:=by simp only [u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,hx]
    simp only [Micro.exec,BinOp.eval,Src.eval,hr,show u2.getReg .x28=word 25 from rfl,word_div hq (by decide : 25 < 2^64) (by decide)]; rfl
  let u4:=(u3.setByte (word 0xfbd2f8) (BitVec.ofNat 8 (q % 25))).setPC 0x36e8#64
  have st4 : Steps verifyImage u3 1 1 u4:=by
    refine step_header (off:=104) (m:=.store .b .x13 .x17 568#64) (c:=1) (by decide) rfl rfl rfl ?_
    have hr : u3.getReg .x13=word 0xfbd0c0:=by simp only [u3,u2,u1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte,ha3]
    have hb : (word (q % 25)).truncate 8 = BitVec.ofNat 8 (q % 25):=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate,BitVec.toNat_setWidth,word_toNat (by omega),BitVec.toNat_ofNat]
    simp only [Micro.exec,StoreKind.width,StoreKind.write,hr,show u3.getReg .x17=word (q % 25) from rfl,
      show accessValid (word 0xfbd0c0 + 568#64) 1=true from by decide,↓reduceIte,hb]; rfl
  refine ⟨u4, Steps.of_eq (st1.trans (st2.trans (st3.trans st4))) rfl rfl,rfl,rfl,?_,?_,getByte_setByte_eq u3 _ _,
    fun _ hne => getByte_setByte_ne u3 hne.symm _⟩
  · intro r hr
    simp only [List.mem_cons,not_or] at hr
    simp only [u4,u3,u2,u1,getReg_setPC,getReg_setByte,getReg_setReg_ne _ (Ne.symm hr.1),
      getReg_setReg_ne _ (Ne.symm hr.2.1),getReg_setReg_ne _ (Ne.symm hr.2.2.1)]
  · exact Outside.setByte_self (lo:=0xfbd2f0) (hi:=0xfbd300) (a:=word 0xfbd2f8) (by decide) (by decide) u3 (by decide) (by decide) _

def qslice:=(headerSlice.drop 105).take 11
theorem code_q : CodeAt verifyImage 0x36e8#64 qslice:=codeAt_sub 105 11 (by decide)
shrincs_block blk_q := symRun {} qslice 0x36e8#64 11

private theorem qinfo {s : MachineState} {tr : Nat} (hpc : s.pc=0x36e8#64)
    (hr : s.getReg .x12=word (tr / 123200)) (ht : tr < side) :
    ∃ t,Steps verifyImage s 11 29 t ∧ t.pc=0x37f8#64 ∧
    t.getReg .x6=word (tr / 154123200 % 206) ∧
    t.getReg .x5=word (tr / 31749379200 % 199) ∧
    t.getReg .x17=word (tr / 6318126460800 % 206) ∧
    (∀ r ∉ ([.x5,.x6,.x17,.x28,.x29] : List Reg),t.getReg r=s.getReg r) ∧
    (∀ a,t.getMem a=s.getMem a) := by
  have hobl : blk_q.res.obligs s:=by
    simp only [Result.obligs,blk_q.res,Oblig.all]
  have hs : Steps verifyImage s 11 29 (blk_q.res.toState s) :=
    Steps.of_eq (symRun_sound blk_q (code_q (verifyImage:=verifyImage)) s hpc hobl) rfl rfl
  refine ⟨_,hs,rfl,?_,?_,?_,?_,fun _=>rfl⟩
  · unfold side at ht
    change rv64_remu (rv64_divu (s.getReg .x12) (word 1251)) (word 206)=_
    rw [hr,
        word_div (by omega : tr / 123200 < 2^64) (by decide : 1251 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 123200 * 1251 = 154123200 from rfl,
        word_rem (by omega : tr / 154123200 < 2^64) (by decide : 206 < 2^64) (by decide)]
  · unfold side at ht
    change rv64_remu (rv64_divu (rv64_divu (s.getReg .x12) (word 1251)) (word 206)) (word 199)=_
    rw [hr,
        word_div (by omega : tr / 123200 < 2^64) (by decide : 1251 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 123200 * 1251 = 154123200 from rfl,
        word_div (by omega : tr / 154123200 < 2^64) (by decide : 206 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 154123200 * 206 = 31749379200 from rfl,
        word_rem (by omega : tr / 31749379200 < 2^64) (by decide : 199 < 2^64) (by decide)]
  · unfold side at ht
    change rv64_remu (rv64_divu (rv64_divu (rv64_divu (s.getReg .x12) (word 1251)) (word 206)) (word 199)) (word 206)=_
    rw [hr,
        word_div (by omega : tr / 123200 < 2^64) (by decide : 1251 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 123200 * 1251 = 154123200 from rfl,
        word_div (by omega : tr / 154123200 < 2^64) (by decide : 206 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 154123200 * 206 = 31749379200 from rfl,
        word_div (by omega : tr / 31749379200 < 2^64) (by decide : 199 < 2^64) (by decide),
        Nat.div_div_eq_div_mul,
        show 31749379200 * 199 = 6318126460800 from rfl,
        word_rem (by omega : tr / 6318126460800 < 2^64) (by decide : 206 < 2^64) (by decide)]

  · intro r h
    cases r <;> first | rfl | exact False.elim (h (by decide))
structure Post5 (s0 s3 : MachineState) (sig : Bytes 2737) (s : MachineState) : Prop where
 pc : s.pc=0x3818#64
 sp : s.getReg .x2=word 0xfbc0b0
 ra : s.getReg .x1=0x1064#64
 a0 : s.getReg .x10=word 80
 a1 : s.getReg .x11=word 0xfbc450
 a2 : s.getReg .x12=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 123200)
 a3 : s.getReg .x13=word 0xfbd0c0
 a4 : s.getReg .x14=word 2600
 a5 : s.getReg .x15=word 2127
 a6 : s.getReg .x16=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat)
 t1 : s.getReg .x6=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 154123200 % 206)
 t0 : s.getReg .x5=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 31749379200 % 199)
 a7 : s.getReg .x17=word (trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat / 6318126460800 % 206)
 tr_lt : trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat < R1R2.Wire.side
 out_lo : Outside 0xfbc0b0 0xfbc200 s0 s3
 out_hi : Outside 0xfbd2d0 0xfbd300 s3 s
 digs : ∀ k < 168,(s.getByte (word (0xfbc0b4 + k))).toNat =
             (runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k 0
 nonces  : let tr := trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat
           s.getByte (word 0xfbd2f4)=BitVec.ofNat 8 (tr % 8) ∧
           s.getByte (word 0xfbd2f5)=BitVec.ofNat 8 (tr / 8 % 7) ∧
           s.getByte (word 0xfbd2f6)=BitVec.ofNat 8 (tr / 56 % 8) ∧
           s.getByte (word 0xfbd2f7)=BitVec.ofNat 8 (tr / 448 % 11) ∧
           s.getByte (word 0xfbd2f8)=BitVec.ofNat 8 (tr / 4928 % 25)
 matched : ∀ i : Fin 36,s.getByte (word (0xfbd2d0 + i.val)) =
             BitVec.ofNat 8 ((runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD (131 + i.val) 0)
theorem stage45_run {s0 s3 : MachineState} {sig : Bytes 2737}
    (hp3 : Post3Valid s0 sig s3) :
    ∃ s5 : MachineState,Steps verifyImage s3 214 262 s5∧Post5 s0 s3 sig s5:=by
  let tr:=trailerValue (A156.Codec.load (A156.Codec.emit sig)).toNat
  have ht : tr < 252497605879411200:=hp3.tr_lt
  have h0 : s3.getReg .x16=word tr:=hp3.a6
  obtain ⟨v0,hs0,pc0,q0,pr0,ou0,hn0,other0⟩ :=
    nonce0 (verifyImage:=verifyImage) hp3.pc hp3.a3 h0 (by omega)
  have pres0 : v0.getReg .x13=word 0xfbd0c0:=(pr0 .x13 (by decide)).trans hp3.a3
  have h1 : v0.getReg .x12=word (tr / 8):=by exact q0
  obtain ⟨v1,hs1,pc1,q1,pr1,ou1,hn1,other1⟩ :=
    nonce1 (verifyImage:=verifyImage) pc0 pres0 h1 (by omega)
  have pres1 : v1.getReg .x13=word 0xfbd0c0:=(pr1 .x13 (by decide)).trans pres0
  have h2 : v1.getReg .x12=word (tr / 56):=by rw [Nat.div_div_eq_div_mul] at q1; exact q1
  obtain ⟨v2,hs2,pc2,q2,pr2,ou2,hn2,other2⟩ :=
    nonce2 (verifyImage:=verifyImage) pc1 pres1 h2 (by omega)
  have pres2 : v2.getReg .x13=word 0xfbd0c0:=(pr2 .x13 (by decide)).trans pres1
  have h3 : v2.getReg .x12=word (tr / 448):=by rw [Nat.div_div_eq_div_mul] at q2; exact q2
  obtain ⟨v3,hs3,pc3,q3,pr3,ou3,hn3,other3⟩ :=
    nonce3 (verifyImage:=verifyImage) pc2 pres2 h3 (by omega)
  have pres3 : v3.getReg .x13=word 0xfbd0c0:=(pr3 .x13 (by decide)).trans pres2
  have h4 : v3.getReg .x12=word (tr / 4928):=by rw [Nat.div_div_eq_div_mul] at q3; exact q3
  obtain ⟨v4,hs4,pc4,q4,pr4,ou4,hn4,other4⟩ :=
    nonce4 (verifyImage:=verifyImage) pc3 pres3 h4 (by omega)
  have pres4 : v4.getReg .x13=word 0xfbd0c0:=(pr4 .x13 (by decide)).trans pres3
  have h5 : v4.getReg .x12=word (tr / 123200):=by rw [Nat.div_div_eq_div_mul] at q4; exact q4

  obtain ⟨s4d,hq,h4d_pc,h4c_t1,h4d_t0,h4d_a7,h4d_p,h4cd_mem⟩:=
    qinfo (verifyImage:=verifyImage) pc4 h5 hp3.tr_lt
  have h4cd_byte : ∀ a,s4d.getByte a=v4.getByte a:=by
    intro a; simp only [MachineState.getByte,h4cd_mem]
  have h4d_out : Outside 0xfbd2f0 0xfbd300 s3 s4d:=fun a ha=>(h4cd_mem a).trans
    ((ou0.trans (ou1.trans (ou2.trans (ou3.trans ou4)))) a ha)
  have h4d_pres : ∀ r ∉ ([.x5,.x6,.x12,.x17,.x28,.x29,.x30] : List Reg),
      s4d.getReg r=s3.getReg r:=by
    intro r hr
    have hnr : r ∉ ([.x12,.x17,.x28] : List Reg):=fun h=>hr (by simp at h ⊢; tauto)
    have hqr : r ∉ ([.x5,.x6,.x17,.x28,.x29] : List Reg):=fun h=>hr (by simp at h ⊢; tauto)
    rw [h4d_p r hqr,pr4 r hnr,pr3 r hnr,pr2 r hnr,pr1 r hnr,pr0 r hnr]
  let p1:=(s4d.setReg .x28 (word 0xfbd2d0)).setPC 0x37fc#64
  have sp1 : Steps verifyImage s4d 1 1 p1:=by
    refine step_header (off:=173) (m := .alu .x28 .add (.reg .x13) (.imm 528#64)) (c:=1) (by decide) h4d_pc rfl rfl ?_
    have hr13 : s4d.getReg .x13=word 0xfbd0c0:=(h4d_pres .x13 (by decide)).trans hp3.a3
    simp only [Micro.exec,BinOp.eval,Src.eval,hr13,h4d_pc,p1]; rfl
  let p2:=(p1.setReg .x29 (word 0xfbc137)).setPC 0x3800#64
  have sp2 : Steps verifyImage p1 1 1 p2:=by
    refine step_header (off:=174) (m := .alu .x29 .add (.reg .x2) (.imm 135#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr2 : p1.getReg .x2=word 0xfbc0b0:=by
      simp only [p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      exact (h4d_pres .x2 (by decide)).trans hp3.sp
    simp only [Micro.exec,BinOp.eval,Src.eval,hr2,p2]; rfl
  let p3:=(p2.setReg .x7 (word 0xfbd2f4)).setPC 0x3804#64
  have sp3 : Steps verifyImage p2 1 1 p3:=by
    refine step_header (off:=175) (m := .alu .x7 .add (.reg .x7) (.imm 1701#64)) (c:=1) (by decide) rfl rfl rfl ?_
    have hr7 : p2.getReg .x7=word 0xfbcc4f:=by
      simp only [p2,p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte]
      exact (h4d_pres .x7 (by decide)).trans hp3.t2
    simp only [Micro.exec,BinOp.eval,Src.eval,hr7,p3]; rfl
  let digsFn : Nat→ Nat:=fun k=>(runPasses (initLimbs (srcWord (A156.Codec.emit sig)))).2.getD k 0
  have hlen : (A156.Codec.emit sig).length=2737:=A156.Codec.octets_length _ _
  have hdig_lt : ∀ i < 36,digsFn (131 + i) < 256:=by
    intro i hi
    have hlt152 : digsFn (131 + i) < 167:=by
      have hspec:=(runPasses_final_trailer (A156.Codec.emit sig) hlen).2.2.2 (131 + i) (by omega)
      dsimp only [digsFn]; rw [hspec]; exact Nat.mod_lt _ (by decide)
    omega
  have hp3_src : ∀ i < 36,(p3.getByte (word (0xfbc137 + i))).toNat=digsFn (131 + i):=by
    intro i hi
    have hb : p3.getByte (word (0xfbc137 + i))=s3.getByte (word (0xfbc137 + i)):=by
      change s4d.getByte (word (0xfbc137 + i))=s3.getByte (word (0xfbc137 + i))
      exact Outside.getByte (by decide) (by decide) h4d_out
        (Or.inl (by rw [word_toNat (by omega)]; omega))
    rw [hb,show 0xfbc137 + i=0xfbc0b4 + (131 + i) by omega]
    exact hp3.digs (131 + i) (by omega)
  obtain ⟨s5,h5loop,h5_pc,_,_,h5_pres,h5_out,h5_mat,h5_other⟩ :=
    stage5_loop (verifyImage:=verifyImage) (digs:=digsFn) rfl
      (by simp only [p3,p2,p1,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      (by simp only [p3,p2,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      (by simp only [p3,getReg_setPC,getReg_setReg_ite,reduceCtorEq,↓reduceIte])
      hp3_src hdig_lt 36 (Nat.le_refl 36)

  have hsteps : Steps verifyImage s3 214 262 s5 :=
    Steps.of_eq (hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hq.trans
      (sp1.trans (sp2.trans (sp3.trans h5loop))))))))) rfl rfl
  have h5_pres_s4d : ∀ r ∉ ([.x7,.x28,.x29,.x30] : List Reg),s5.getReg r=s4d.getReg r:=by
    intro r hr
    have h7 : r ≠ .x7:=fun h=>hr (by simp [h])
    have h28 : r ≠ .x28:=fun h=>hr (by simp [h])
    have h29 : r ≠ .x29:=fun h=>hr (by simp [h])
    have h30 : r ≠ .x30:=fun h=>hr (by simp [h])
    have e1:=h5_pres r (by simp [h28,h29,h30])
    simpa only [p3,p2,p1,getReg_setPC,getReg_setReg_ne _ (Ne.symm h7),
      getReg_setReg_ne _ (Ne.symm h28),getReg_setReg_ne _ (Ne.symm h29)] using e1
  have hout_hi : Outside 0xfbd2d0 0xfbd300 s3 s5 :=
    Outside.trans (Outside.mono h4d_out (by decide) (by decide))
      (Outside.mono h5_out (by decide) (by decide))
  have hp3_byte : ∀ a,p3.getByte a=s4d.getByte a:=fun _=>rfl
  refine ⟨s5,hsteps,{
    pc:=by simpa using h5_pc
    sp:=(h5_pres_s4d .x2 (by decide)).trans ((h4d_pres .x2 (by decide)).trans hp3.sp)
    ra:=(h5_pres_s4d .x1 (by decide)).trans ((h4d_pres .x1 (by decide)).trans hp3.ra)
    a0:=(h5_pres_s4d .x10 (by decide)).trans ((h4d_pres .x10 (by decide)).trans hp3.a0)
    a1:=(h5_pres_s4d .x11 (by decide)).trans ((h4d_pres .x11 (by decide)).trans hp3.a1)
    a2:=(h5_pres_s4d .x12 (by decide)).trans ((h4d_p .x12 (by decide)).trans h5)
    a3:=(h5_pres_s4d .x13 (by decide)).trans ((h4d_pres .x13 (by decide)).trans hp3.a3)
    a4:=(h5_pres_s4d .x14 (by decide)).trans ((h4d_pres .x14 (by decide)).trans hp3.a4)
    a5:=(h5_pres_s4d .x15 (by decide)).trans ((h4d_pres .x15 (by decide)).trans hp3.a5)
    a6:=(h5_pres_s4d .x16 (by decide)).trans ((h4d_pres .x16 (by decide)).trans hp3.a6)
    t1:=(h5_pres_s4d .x6 (by decide)).trans h4c_t1
    t0:=(h5_pres_s4d .x5 (by decide)).trans h4d_t0
    a7:=(h5_pres_s4d .x17 (by decide)).trans h4d_a7
    tr_lt:=hp3.tr_lt
    out_lo:=hp3.out
    out_hi:=hout_hi
    digs:=by
      intro k hk
      rw [Outside.getByte (by decide) (by decide) hout_hi
        (Or.inl (by rw [word_toNat (by omega)]; omega))]
      exact hp3.digs k hk
    nonces:=by
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [h5_other 0xfbd2f4 (Or.inr (by decide)) (by decide),hp3_byte,h4cd_byte,other4 _ (by decide),other3 _ (by decide),other2 _ (by decide),other1 _ (by decide)]; exact hn0
      · rw [h5_other 0xfbd2f5 (Or.inr (by decide)) (by decide),hp3_byte,h4cd_byte,other4 _ (by decide),other3 _ (by decide),other2 _ (by decide)]; exact hn1
      · rw [h5_other 0xfbd2f6 (Or.inr (by decide)) (by decide),hp3_byte,h4cd_byte,other4 _ (by decide),other3 _ (by decide)]; exact hn2
      · rw [h5_other 0xfbd2f7 (Or.inr (by decide)) (by decide),hp3_byte,h4cd_byte,other4 _ (by decide)]; exact hn3
      · rw [h5_other 0xfbd2f8 (Or.inr (by decide)) (by decide),hp3_byte,h4cd_byte]; exact hn4
    matched:=fun i=>h5_mat i.val i.isLt
  }⟩
end A156.LinkedDecode.Header
end Alternative2739
