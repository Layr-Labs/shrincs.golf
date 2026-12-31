import ShrincsGolfCandidate.Match.Machine.SignerDecoder
import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Dig
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Survive.Starts (Parts)
open StrideRun
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
namespace Retry
def Protected (s t : MachineState) : Prop :=
  ∀ a : Nat, (0x10000 ≤ a ∧ a < 0x19000) ∨ (0xb80000 ≤ a ∧ a < 0xeda000) →
    cell t a = cell s a
variable {s t : MachineState} {j : Nat} {cache : PrefixCache}
theorem WinList.keep_heap (mem : ∀ a, 0xb80000 ≤ a ∧ a < 0xeda000 → cell t a = cell s a) {l : Nat} (hl : l < 3)
    {xs : List (Nat × Selected)} (len : xs.length ≤ REJ_CAP+1)
    (h : WinList s l xs) : WinList t l xs := by
  induction xs with
  | nil => trivial
  | cons pair xs ih =>
    obtain ⟨key,win⟩ := pair
    obtain ⟨a,b⟩ := h
    rw [List.length_cons] at len
    have le : xs.length ≤ 25 := by unfold REJ_CAP at len; omega
    have room (i : Nat) (hi : i ≤ 22) :
        cell t (recordAt l xs.length + 8*i) = cell s (recordAt l xs.length + 8*i) := by
      apply mem
      unfold recordAt base SFit.retry
      omega
    refine ⟨⟨a.bound,(room 0 (by decide)).trans a.key,?_,a.size,fun c hc =>
      ⟨(a.digit c hc).1,(room (1+c) ?_).trans (a.digit c hc).2⟩⟩,ih (by omega) b⟩
    · refine Survive.Release.pair (a := heap l xs.length) (b := heap l xs.length)
        (s := s) (by omega) ?_ a.pair
      intro k hk
      have max : Survive.Release.words l ≤ (if l = 1 then 8192 else 4096) := by interval_cases l <;> decide
      apply mem
      unfold heap base SFit.retry
      split_ifs at max ⊢ <;> omega
    · have max : htL (l+1) ≤ 22 := by interval_cases l <;> decide
      omega
theorem WinList.keep (mem : Protected s t) {l : Nat} (hl : l < 3)
    {xs : List (Nat × Selected)} (len : xs.length ≤ REJ_CAP+1)
    (h : WinList s l xs) : WinList t l xs := WinList.keep_heap (fun a ha => mem a (.inr ha)) hl len h
theorem PrefixAt.keep (mem : Protected s t) (h : PrefixAt s j cache) : PrefixAt t j cache := by
  have cap : j ≤ 26 := h.count.trans (by decide)
  have bad (a : Nat) (lo : 0x18100 ≤ a) (hi : a ≤ 0x18200)
      (xs : List Nat) (len : xs.length ≤ j) (b : BadList s a xs) : BadList t a xs := by
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      rw [List.length_cons] at len
      exact ⟨b.1,(mem _ (by left; omega)).trans b.2.1,ih (by omega) b.2.2⟩
  refine ⟨h.count,?_,?_,⟨h.b1.1,(mem _ (by decide)).trans h.b1.2.1,
    bad _ (by decide) (by decide) _ h.b1.1 h.b1.2.2⟩,⟨h.b0.1,(mem _ (by decide)).trans h.b0.2.1,
    bad _ (by decide) (by decide) _ h.b0.1 h.b0.2.2⟩,?_⟩
  · intro l hl
    rw [bit,mem _ (by left; omega)]; exact h.b3 l hl
  · intro l hl
    rw [bit,mem _ (by left; omega)]; exact h.b2 l hl
  · intro l hl
    obtain ⟨len,num,wins⟩ := h.win l hl
    exact ⟨len,(mem _ (by left; omega)).trans num,WinList.keep mem hl (len.trans h.count) wins⟩
end Retry
namespace Survive.Loop
variable {im : Image} {p : Parts} {pc : Word} {s t u : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x ans : BitVec 256}
    {fuel i j : Nat} {cache : PrefixCache}
def clob : List Reg := .x1 :: .x4 :: leafClob
theorem Live.keep (h : p.Fits) (a : Live p s sk msg top x fuel i j cache)
    (reg : RegsPreserved clob s t)
    (mem : ∀ q : Word, q.toNat < 80 ∨ 0x10000 ≤ q.toNat → t.getMem q = s.getMem q)
    (suf : Suffix t msg) : Live p t sk msg top x fuel i j cache := by
  refine ⟨Release.inputs h a.inp (fun q hq => mem q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo _ => mem q (by omega)),a.bans.keep ?_,fun l hl =>
      (mem _ ?_).trans (a.carries l hl),suf,?_,(reg _ (by decide)).trans a.stack,
    (reg _ (by decide)).trans a.remaining,(reg _ (by decide)).trans a.rejected,
    (reg _ (by decide)).trans a.base,(reg _ (by decide)).trans a.upper,
    (reg _ (by decide)).trans a.lower,(reg _ (by decide)).trans a.short,
    (reg _ (by decide)).trans a.table⟩
  · intro k hk
    change k < 4096 at hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro k hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide)]
    exact a.salt
theorem ReadAt.after_hash (h : p.Fits) (r : ReadAt p pc sk msg top x fuel i j cache s t ans) :
    Live p t sk msg top x (fuel+1) i j cache := by
  apply r.live.keep h (r.regs.mono (by decide)) _ r.suffixAt
  exact fun q hq => r.mem q (by simp [trialWrites]; omega)
theorem Answer.out (a : Answer s ans) : HoutAt s ans := by
  intro k hk
  interval_cases k
  · exact a.w0
  · exact a.w1
  · exact a.w2
  · exact a.w3
namespace Gate
open ShrincsGolfCandidate.CodeW.Dig (pick)
open ShrincsGolfCandidate.CodeW.Dig.M (dgRaw dgF1 dgF3 dgV3 dgV3_lt dg_fields dw dw_lt hout_dw read_block shr_nat shl_nat and_nat)
open ShrincsGolfCandidate.CodeW.Paired (allowed readAll out)
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open ShrincsGolfCandidate.S2769.Machine.Mid (joint good allowed_iff carry saved_position item)
def checkHmsgInline : List (BitVec 32) := [
  0x00ff2337#32, 0x56830313#32, 0x048b3703#32, 0x01a75713#32, 0x00033383#32, 0xfa7772e3#32,
  0x058b3803#32, 0x00833383#32, 0x02775e33#32, 0x010e1e13#32, 0x03085e93#32, 0x01de0e33#32, 0x01033383#32, 0xf87e72e3#32,
  0x01833383#32, 0x027e75b3#32, 0x040b3f03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32, 0x02775e33#32, 0x08700393#32,
  0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x01de6663#32,
  0x138e0e13#32, 0x00600393#32, 0x027e5633#32]
def carryCode : List (BitVec 32) := [0x00361313#32, 0x006d0333#32, 0x00033303#32, 0xf26594e3#32]
def upper : List (BitVec 32) := [0x00060313#32, 0x018000ef#32]
def lower : List (BitVec 32) := [0x00961213#32, 0x00d26233#32, 0x20020313#32, 0x008000ef#32]
def skip : List (BitVec 32) := [0x0780006f#32]
def bitTestBody : List (BitVec 32) := [
  0x00635393#32, 0x00339393#32, 0x017383b3#32, 0x0003b383#32, 0x0063d3b3#32, 0x0013f393#32, 0xee0398e3#32]
def bitTest : List (BitVec 32) := bitTestBody ++ [0x00008067#32]
def prepHoleG : List (BitVec 32) := [
  0x00053703#32, 0x00853783#32, 0xf6173813#32, 0xfff7b893#32, 0x01186833#32, 0x00481813#32,
  0x00e5b023#32, 0x00f5b423#32, 0x010585b3#32, 0x01050513#32, 0xfcd51ce3#32, 0x1b80006f#32, 0x00000013#32]
def padGate : List (BitVec 32) := [0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32, 0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x9d5fd06f#32]
def code := checkHmsgInline ++ (carryCode ++ (upper ++ (lower ++ (skip ++ (bitTest ++ (prepHoleG ++ padGate))))))
structure At (im : Image) (pc : Word) : Prop where
  checkAt : CodeAt im (pc+116) checkHmsgInline
  carryAt : CodeAt im (pc+248) carryCode
  upperAt : CodeAt im (pc+264) upper
  lowerAt : CodeAt im (pc+272) lower
  skipAt : CodeAt im (pc+288) skip
  bitTestAt : CodeAt im (pc+292) bitTest
  prepAt : CodeAt im (pc+324) prepHoleG
  padAt : CodeAt im (pc+376) padGate
theorem placed (hc : CodeAt im (pc+116) code) : At im pc := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+116+132) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨c,b⟩ := Fold91.split_code b
  change CodeAt im (pc+248+16) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨d,b⟩ := Fold91.split_code b
  change CodeAt im (pc+264+8) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨e,b⟩ := Fold91.split_code b
  change CodeAt im (pc+272+16) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨f,b⟩ := Fold91.split_code b
  change CodeAt im (pc+288+4) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨g,b⟩ := Fold91.split_code b
  change CodeAt im (pc+292+32) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨h,k⟩ := Fold91.split_code b
  change CodeAt im (pc+324+52) _ at k; rw [BitVec.add_assoc] at k
  exact ⟨a,c,d,e,f,g,h,k⟩
private def ckA : List (BitVec 32) := checkHmsgInline.take 6
private def ckD : List (BitVec 32) := (checkHmsgInline.drop 6).take 8
private def ckE : List (BitVec 32) := (checkHmsgInline.drop 14).take 16
private def ckF : List (BitVec 32) := (checkHmsgInline.drop 30).take 2
private def ckG : List (BitVec 32) := (checkHmsgInline.drop 32).take 1
shrincs_block ckSymA := symRun {} ckA 0x1000#64 6
shrincs_block ckSymD := symRun {} ckD 0x1000#64 8
shrincs_block ckSymE := symRun {} ckE 0x1000#64 16
shrincs_block ckSymF := symRun {} ckF 0x1000#64 2
shrincs_block ckSymG := symRun {} ckG 0x1000#64 1
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl
shrincs_block compareCarry := symRun {} carryCode 0x1000#64 4
shrincs_block upperPre := symRun {} (upper.take 1) 0x1000#64 1
shrincs_block lowerPre := symRun {} (lower.take 3) 0x1000#64 3
shrincs_block bitBodyBlk := symRun {} bitTestBody 0x1000#64 7
theorem bit_test (w : Word) (i : Nat) : ((w >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64 != 0#64) = w.getLsbD (i % 64) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD, Nat.testBit]
  generalize i % 64 = k
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm]; rfl
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 19) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega
def Alone (s t : MachineState) := RegsPreserved [.x1,.x4,.x6,.x7] s t ∧ ∀ q, t.getMem q = s.getMem q
theorem Alone.trans (a : Alone s t) (b : Alone t u) : Alone s u :=
  ⟨a.1.trans b.1 (by decide) (by decide),fun q => (b.2 q).trans (a.2 q)⟩
theorem checkHmsg_inline_run (hc : CodeAt im (pc+116) checkHmsgInline) (hp : s.pc = pc+116)
    (x22 : s.getReg .x22 = 0x1000#64) (ro : Mid.Gate.ConstAt s) (out : HoutAt s ans) :
    ∃ t k cyc, k ≤ 33 ∧ cyc ≤ 55 ∧ Steps im s k cyc t ∧
      RegsPreserved clob s t ∧ (∀ q, t.getMem q = s.getMem q) ∧
      match PairedVerify.read ans with
      | none => t.pc = pc+44
      | some (gd,c) => t.pc = pc+248 ∧ t.getReg .x11 = w c ∧
          t.getReg .x12 = w gd.pos.lf3.val ∧ t.getReg .x13 = w gd.pos.lf2.val := by
  obtain ⟨c0, c2, c5, c6⟩ := id ro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields ans
  have l0 := dw_lt ans 0
  have l1 := dw_lt ans 1
  have l3 := dw_lt ans 3
  have pbase : pc + 116 + BitVec.ofNat 64 (4 * 0) = pc + 116 := BitVec.add_zero _
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 6 rfl (by decide) ckSymA ckIndA rfl s (hp.trans pbase.symm) (by
    simp only [Result.obligs, ckSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x22]; decide)
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 ans) := by
    rw [v1]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, x22, BitVec.reduceAdd]
    rw [f1, ← shr_nat 26 l1, ← hout_dw out 1 (by decide)]; rfl
  have g6 : t1.getReg .x6 = 0xff2568#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE) := (v1 _).trans c0
  have g22 : t1.getReg .x22 = 0x1000#64 := (r1 .x22 (by decide)).trans x22
  have p1' : t1.pc = (if dgF1 ans < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE then pc + 116 + BitVec.ofNat 64 (4 * 6) else pc + 44) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 ans < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE) := by
      rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x0fb8#64 else 0x1018#64) + (pc + 116 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by
      rw [p1, v1, v1]; rfl
    rw [e', e, pbase]
    by_cases h : dgF1 ans < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]
      exact (bv_reloc_off pc 116 4120 140 rfl).trans (BitVec.add_assoc pc 116 24).symm
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]
      exact bv_reloc_off pc 116 4024 44 rfl
  by_cases h1 : dgF1 ans < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    refine ⟨t1, _, _, by simp [ckSymA.res], by simp [ckSymA.res], s1, r1.mono (by decide), m1, ?_⟩
    unfold PairedVerify.read
    rw [CodeW.Paired.decode, dif_neg fun h => h1 ((allowed_iff ans).1 h).1]
    exact p1'
  rw [if_pos h1] at p1'
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 6 8 rfl (by decide) ckSymD ckIndD rfl t1 p1' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6, g22]; decide)
  replace r4 : RegsPreserved [.x7, .x16, .x28, .x29] t1 t4 := r4 _ rfl
  have hG : joint ans < 2 ^ 64 := by unfold joint; omega
  have d3 : s.getMem 0x1058#64 = BitVec.ofNat 64 (dgF3 ans) := by
    rw [f3, pow_zero, Nat.div_one]; exact hout_dw out 3 (by decide)
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (joint ans) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, g22, BitVec.reduceAdd, m1, c2, e14, d3,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [rv64_divu_ofNat _ Mid.Gate.HMSG_BASE (by omega) (by decide) (by decide),
      shl_nat 16 (by decide) (by unfold Mid.Gate.HMSG_BASE; omega), shr_nat 48 (by omega), bv_ofNat_add]
    rfl
  have g7' : t4.getReg .x7 = BitVec.ofNat 64 (Mid.Gate.HMSG_K * Mid.Gate.HMSG_T) := by
    rw [v4, ← c5, ← m1]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = (if joint ans < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T then pc + 116 + BitVec.ofNat 64 (4 * 14) else pc + 44) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (joint ans < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T) := by
      rw [e28, g7']; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x0fa0#64 else 0x1020#64) + (pc + 116 + BitVec.ofNat 64 (4 * 6) - 0x1000#64) := by
      rw [p4, v4, v4]; rfl
    rw [e', e, show pc + 116 + BitVec.ofNat 64 (4 * 6) = pc + 140 from BitVec.add_assoc pc 116 24]
    by_cases h : joint ans < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]
      exact (bv_reloc_off pc 140 4128 172 rfl).trans (BitVec.add_assoc pc 116 56).symm
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]
      exact bv_reloc_off pc 140 4000 44 rfl
  have r04 : RegsPreserved leafClob s t4 := r1.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m1 m)
  have s04 := s1.trans s4
  by_cases h4 : joint ans < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T
  swap
  · rw [if_neg h4] at p4'
    refine ⟨t4, _, _, by simp [ckSymA.res, ckSymD.res], by simp [ckSymA.res, ckSymD.res], s04, r04.mono (by decide), m04, ?_⟩
    unfold PairedVerify.read
    rw [CodeW.Paired.decode, dif_neg fun h => h4 ((allowed_iff ans).1 h).2]
    exact p4'
  rw [if_pos h4] at p4'
  have g6' : t4.getReg .x6 = 0xff2568#64 := (r4 .x6 (by decide)).trans g6
  have g22' : t4.getReg .x22 = 0x1000#64 := (r4 .x22 (by decide)).trans g22
  have g14' : t4.getReg .x14 = BitVec.ofNat 64 (dgF1 ans) := (r4 .x14 (by decide)).trans e14
  have w0 := (m04 _).trans (hout_dw out 0 (by decide))
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hc 14 16 rfl (by decide) ckSymE ckIndE rfl t4 p4' (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6', g22']; decide)
  replace r5 : RegsPreserved leafClob t4 t5 := r5 _ rfl
  have e11 : t5.getReg .x11 = BitVec.ofNat 64 (joint ans % Mid.Gate.HMSG_T) := by
    rw [v5]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, g6', e28, BitVec.reduceAdd]
    rw [m04, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t5.getReg .x13 = BitVec.ofNat 64 (dgRaw ans / 2 ^ 9 % 512) := by
    rw [v5]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, g22', BitVec.reduceAdd]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_); omega
  have hV : dgV3 ans = dgF1 ans / 39 % 135 * 2 ^ 4 + dw ans 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt ans
  have e28' : rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x22 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 ans) := by
    rw [g14', g22', show (0x1000#64 : Word) + 64#64 = 0x1040#64 from rfl, w0, shr_nat 25 l0,
      rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide),
      shl_nat 4 (by decide) (by omega), show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t5.getReg .x28 = BitVec.ofNat 64 (dgV3 ans) := (v5 _).trans e28'
  have p5' : t5.pc = pc + 116 + BitVec.ofNat 64 (4 * if dgV3 ans < 1560 then 32 else 30) := by
    have e : (rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x22 + 64#64) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 ans < 1560) := by
      rw [e28']; exact bv_ult_nat (by omega) (by decide)
    rw [p5]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off (pc + 116) _ _ _ (by decide)
  have hm5 : ∀ m, t5.getMem m = s.getMem m := fun m => (m5 m).trans (m04 m)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (fun _ h => h)
  obtain ⟨t6, n6, hn6, s6, p6, r6, m6, N, B, e7, e28'', hB0, hB, hN, hval⟩ :
      ∃ t6 n6, n6 ≤ 2 ∧ Steps im t5 n6 n6 t6 ∧ t6.pc = pc + 116 + BitVec.ofNat 64 (4 * 32) ∧
        RegsPreserved [.x7, .x28] t5 t6 ∧ (∀ m, t6.getMem m = t5.getMem m) ∧
        ∃ N B, t6.getReg .x7 = BitVec.ofNat 64 B ∧ t6.getReg .x28 = BitVec.ofNat 64 N ∧
          0 < B ∧ B < 7 ∧ N < 2 ^ 64 ∧ pick 312 (dgV3 ans) = N / B := by
    have hpk : pick 312 (dgV3 ans) = if dgV3 ans < 1560 then dgV3 ans / 5 else 312 + (dgV3 ans - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 ans < 1560
    · rw [if_pos h] at p5'
      simp only [if_pos h]
      exact ⟨t5, 0, by omega, Steps.refl _, p5', fun _ _ => rfl, fun _ => rfl, dgV3 ans, 5, v5 _, f28, by decide, by decide, by omega, rfl⟩
    · rw [if_neg h] at p5'
      simp only [if_neg h]
      obtain ⟨t6, s6, v6, p6, r6, m6⟩ := plain_block hc 30 2 rfl (by decide) ckSymF ckIndF rfl rfl t5 p5'
      refine ⟨t6, 2, le_rfl, s6, p6.trans (bv_reloc_off (pc + 116) _ _ _ (by simp [ckSymF.res, E.eval])), r6 _ rfl, m6,
        dgV3 ans + 312, 6, v6 _, ?_, by decide, by decide, by omega, by omega⟩
      rw [v6]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval, f28]; exact bv_ofNat_add _ 312
  obtain ⟨t7, s7, v7, p7, r7, m7⟩ := plain_block hc 32 1 rfl (by decide) ckSymG ckIndG rfl rfl t6 p6
  replace r7 : RegsPreserved [.x12] t6 t7 := r7 _ rfl
  have r07 : RegsPreserved leafClob s t7 := (r05.trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  have hh := (allowed_iff ans).2 ⟨h1, h4⟩
  refine ⟨t7, _, _, ?_, ?_, ((s04.trans s5).trans s6).trans s7, r07.mono (by decide),
    fun m => (m7 m).trans ((m6 m).trans (hm5 m)), ?_⟩
  · simp only [ckSymA.res, ckSymD.res, ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymA.res, ckSymD.res, ckSymE.res, ckSymG.res]; omega
  · unfold PairedVerify.read
    rw [CodeW.Paired.decode, dif_pos hh]
    change t7.pc = pc + 248 ∧ t7.getReg .x11 = w (CodeW.Paired.out (readAll ans hh)).2.2.val ∧
      t7.getReg .x12 = w (item ans hh).pos.lf3.val ∧ t7.getReg .x13 = w (item ans hh).pos.lf2.val
    rw [Mid.carry, saved_position]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [p7]
      exact (bv_reloc_off (pc + 116) _ _ _ (by simp [ckSymG.res, E.eval])).trans (BitVec.add_assoc pc 116 132)
    · rw [r7 _ (by decide), r6 _ (by decide), e11]
    · rw [v7]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval, e7, e28'']
      rw [rv64_divu_ofNat _ _ hN hB0 (by omega), ← hval]; rfl
    · rw [r7 _ (by decide), r6 _ (by decide), e13]; rfl
theorem carry_run (hc : At im pc) (hp : s.pc = pc+248) {lf c : Nat} (hl : lf < 412)
    (bound : c < 2 ^ 64) (x11 : s.getReg .x11 = w c) (x12 : s.getReg .x12 = w lf)
    (x26 : s.getReg .x26 = 0x19000) (load : s.getMem (w (0x19000+8*lf)) = w (target top lf)) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if c = target top lf then pc+264 else pc+44) ∧ Alone s t := by
  have addr : s.getReg .x26 + (s.getReg .x12 <<< 3) = w (0x19000+8*lf) := by
    rw [x26,x12,w,bv_shl_ofNat_eq _ _ (by decide) (by omega)]
    change BitVec.ofNat 64 0x19000 + _ = _
    rw [bv_ofNat_add,Nat.mul_comm]; rfl
  have lt : target top lf < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (show 0 < WIRE_T by decide)) (by decide)
  have eq : w c = w (target top lf) ↔ c = target top lf := by
    rw [← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt bound,bv_ofNat_toNat_of_lt lt]
  refine ⟨_,symRun_reloc compareCarry rfl hc.carryAt s hp ?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,compareCarry.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getReg .x11 != s.getMem (s.getReg .x26 + (s.getReg .x12 <<< 3))
      then 3892#64 else 4112#64) + (pc+248-0x1000) = _
    simp only [addr,load,x11,bne_iff_ne,ne_eq,eq,ite_not]
    split
    · exact bv_reloc_off pc 248 4112 264 rfl
    · exact bv_reloc_off pc 248 3892 44 rfl
theorem bitTest_run (hc : At im pc) (hp : s.pc = pc+292) {idx : Nat} (hi : idx < 2 ^ 19)
    (x6 : s.getReg .x6 = w idx) (x23 : s.getReg .x23 = 0x10000#64) {ret : Word}
    (x1 : s.getReg .x1 = ret) (heven : ret.toNat % 2 = 0) :
    ∃ t k, k ≤ 8 ∧ Steps im s k k t ∧
      t.pc = (if Retry.bit s 0x10000 idx then pc+44 else ret) ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨cBody, cRet⟩ := Fold91.split_code hc.bitTestAt
  change CodeAt im (pc+292+28) [0x00008067#32] at cRet
  rw [BitVec.add_assoc] at cRet
  let u := bitBodyBlk.res.st.toState s (bitBodyBlk.res.pc.eval s + (pc+292-0x1000#64))
  have st : Steps im s 7 7 u := symRun_reloc bitBodyBlk rfl cBody s hp (by
    simp only [Result.obligs,bitBodyBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    rw [x6,x23]; exact bitOK idx 0x10000 hi (by decide) (by decide))
  have pu : u.pc = (if Retry.bit s 0x10000 idx then pc+44 else pc+320) := by
    change (if (s.getMem ((s.getReg .x6 >>> 6) <<< 3 + s.getReg .x23) >>>
        ((s.getReg .x6).toNat % 64)) &&& 1#64 != 0#64 then 3848#64 else 4124#64) +
      (pc+292-0x1000) = _
    rw [x6,x23,w,bitA idx 0x10000 (by omega),bit_test,Retry.bit,Retry.cell]
    split
    · exact bv_reloc_off pc 292 3848 44 rfl
    · exact bv_reloc_off pc 292 4124 320 rfl
  have ru : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  by_cases hb : Retry.bit s 0x10000 idx = true
  · rw [if_pos hb] at pu ⊢
    exact ⟨u, 7, by decide, st, pu, ru, fun _ => rfl⟩
  · rw [if_neg hb] at pu ⊢
    have retStep := Steps.of_ret cRet 0 rfl u (pu.trans (BitVec.add_zero _).symm)
    have hpc : (u.setPC (u.getReg .x1 &&& ~~~1#64)).pc = ret := by
      change u.getReg .x1 &&& ~~~1#64 = ret
      rw [show u.getReg .x1 = ret from (ru .x1 (by decide)).trans x1, bv_and_not_one_of_even heven]
    exact ⟨_, 8, le_rfl, st.trans retStep, hpc,
      fun r hr => MachineState.getReg_setPC.trans (ru r hr), fun _ => rfl⟩
theorem upper_run (hc : At im pc) (hp : s.pc = pc+264) {lf : Nat} (hl : lf < 512)
    (x12 : s.getReg .x12 = w lf) (x23 : s.getReg .x23 = 0x10000#64) :
    ∃ t k, k ≤ 10 ∧ Steps im s k k t ∧ t.pc = (if Retry.bit s 0x10000 lf then pc+44 else pc+272) ∧ Alone s t := by
  have cPre : CodeAt im (pc+264) (upper.take 1) := by
    have h := CodeAt.sub hc.upperAt 0 1 (by decide)
    simpa only [List.drop_zero, show pc+264 + BitVec.ofNat 64 (4*0) = pc+264 from BitVec.add_zero _] using h
  let v1 := upperPre.res.st.toState s (upperPre.res.pc.eval s + (pc+264-0x1000#64))
  have s1 : Steps im s 1 1 v1 := symRun_reloc upperPre rfl cPre s hp trivial
  have p1 : v1.pc = pc+268 := bv_reloc_off pc 264 4100 268 rfl
  have r1 : RegsPreserved [.x6] s v1 := SymState.regsPreserved rfl s _
  have fJal : fetch im v1 = some (.base (.JAL .x1 24)) :=
    (CodeAt.fetch_at hc.upperAt 1 0x018000ef#32 rfl v1 (p1.trans (BitVec.add_assoc pc 264 4).symm)).trans rfl
  have s2 := Steps.of_jal_ra fJal
  rw [p1, BitVec.add_assoc, BitVec.add_assoc] at s2
  let v2 := (v1.setReg .x1 (pc+272)).setPC (pc+292)
  change Steps im v1 1 1 v2 at s2
  have r2 : RegsPreserved [.x1] v1 v2 := fun r hr => by
    rw [show v2 = _ from rfl, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by intro e; subst e; exact hr (by decide))]
  have hev : (pc+272).toNat % 2 = 0 := by have := hc.lowerAt.2.1; omega
  have v2_6 : v2.getReg .x6 = w lf := (r2 .x6 (by decide)).trans x12
  obtain ⟨t, k, hk, s3, pt, r3, m3⟩ := bitTest_run hc rfl (by omega) v2_6
    ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans x23)) rfl hev
  have hbit : Retry.bit v2 0x10000 lf = Retry.bit s 0x10000 lf := rfl
  rw [hbit] at pt
  exact ⟨t, 2+k, by omega, (s1.trans s2).trans s3, pt,
    ((r1.trans r2 (c := [.x1,.x4,.x6,.x7]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)), m3⟩
theorem bit_shift512 (s : MachineState) (k : Nat) :
    Retry.bit s 0x10000 (512 + k) = Retry.bit s 0x10040 k := by
  unfold Retry.bit Retry.cell
  rw [show (512 + k) / 64 = 8 + k / 64 by omega, show (512 + k) % 64 = k % 64 by omega,
    show 0x10000 + 8 * (8 + k / 64) = 0x10040 + 8 * (k / 64) by omega]
theorem lower_run (hc : At im pc) (hp : s.pc = pc+272) {a b : Nat} (ha : a < 512) (hb : b < 512)
    (x12 : s.getReg .x12 = w a) (x13 : s.getReg .x13 = w b) (x23 : s.getReg .x23 = 0x10000#64) :
    ∃ t k, k ≤ 12 ∧ Steps im s k k t ∧ t.pc = (if Retry.bit s 0x10040 (512*a+b) then pc+44 else pc+288) ∧
      Alone s t ∧ t.getReg .x4 = w (512*a+b) := by
  have key : s.getReg .x12 <<< 9 ||| s.getReg .x13 = BitVec.ofNat 64 (512*a+b) := by
    rw [x12,x13,w,w,idx2 ha hb,Nat.mul_comm]
  have cPre : CodeAt im (pc+272) (lower.take 3) := by
    have h := CodeAt.sub hc.lowerAt 0 3 (by decide)
    simpa only [List.drop_zero, show pc+272 + BitVec.ofNat 64 (4*0) = pc+272 from BitVec.add_zero _] using h
  let v1 := lowerPre.res.st.toState s (lowerPre.res.pc.eval s + (pc+272-0x1000#64))
  have s1 : Steps im s 3 3 v1 := symRun_reloc lowerPre rfl cPre s hp trivial
  have p1 : v1.pc = pc+284 := bv_reloc_off pc 272 4108 284 rfl
  have r1 : RegsPreserved [.x4,.x6] s v1 := SymState.regsPreserved rfl s _
  have fJal : fetch im v1 = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc.lowerAt 3 0x008000ef#32 rfl v1 (p1.trans (BitVec.add_assoc pc 272 12).symm)).trans rfl
  have s2 := Steps.of_jal_ra fJal
  rw [p1, BitVec.add_assoc, BitVec.add_assoc] at s2
  let v2 := (v1.setReg .x1 (pc+288)).setPC (pc+292)
  change Steps im v1 1 1 v2 at s2
  have r2 : RegsPreserved [.x1] v1 v2 := fun r hr => by
    rw [show v2 = _ from rfl, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by intro e; subst e; exact hr (by decide))]
  have hev : (pc+288).toNat % 2 = 0 := by have := hc.skipAt.2.1; omega
  have v1_4 : v1.getReg .x4 = w (512*a+b) := key
  have v2_4 : v2.getReg .x4 = w (512*a+b) := (r2 .x4 (by decide)).trans v1_4
  have v2_6 : v2.getReg .x6 = w (512 + (512*a+b)) := by
    rw [r2 .x6 (by decide)]
    change (s.getReg .x12 <<< 9 ||| s.getReg .x13) + 512#64 = w (512 + (512*a+b))
    rw [key, bv_ofNat_add, Nat.add_comm]
  obtain ⟨t, k, hk, s3, pt, r3, m3⟩ := bitTest_run hc rfl (by omega) v2_6
    ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans x23)) rfl hev
  have hbit : Retry.bit v2 0x10000 (512 + (512*a+b)) = Retry.bit s 0x10040 (512*a+b) :=
    bit_shift512 s (512*a+b)
  rw [hbit] at pt
  exact ⟨t, 4+k, by omega, (s1.trans s2).trans s3, pt,
    ⟨(r1.trans r2 (c := [.x1,.x4,.x6,.x7]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), m3⟩,
    (r3 .x4 (by decide)).trans v2_4⟩
def Verdict (pc : Word) (top : Scheme.Top) (cache : PrefixCache) (ans : BitVec 256)
    (t : MachineState) : Prop :=
  match PairedVerify.target (target top) ans with
  | none => t.pc = pc+44
  | some gd => if cache.banned gd.pos then t.pc = pc+44 else
      t.pc = pc+288 ∧ t.getReg .x4 = w (512*gd.pos.lf3.val+gd.pos.lf2.val) ∧
      t.getReg .x11 = w (target top gd.pos.lf3.val) ∧
      t.getReg .x12 = w gd.pos.lf3.val ∧ t.getReg .x13 = w gd.pos.lf2.val
theorem run (h : p.Fits) (hc : At p.image pc)
    (r : ReadAt p pc sk msg top x fuel i j cache s t ans) :
    ∃ k cyc u, k ≤ 59 ∧ cyc ≤ 81 ∧ Steps p.image t k cyc u ∧
      Live p u sk msg top x (fuel+1) i j cache ∧ HoutAt u ans ∧ Verdict pc top cache ans u := by
  have a := r.after_hash h
  have out := Answer.out r.ansAt
  obtain ⟨v,n,c,hn,hc',step,reg,mem,post⟩ :=
    checkHmsg_inline_run hc.checkAt r.pos a.base (p.table_at h a.inp.1).2.2.1 out
  have keep (u) (regs : RegsPreserved clob t u) (eq : ∀ q, u.getMem q = t.getMem q) :=
    a.keep h regs (fun q _ => eq q)
      ⟨fun l hl => (eq _).trans (r.suffixAt.1 l hl),(eq _).trans r.suffixAt.2⟩
  have av := keep v reg mem
  unfold Verdict PairedVerify.target
  rcases dec : PairedVerify.read ans with _ | ⟨gd,cv⟩ <;> rw [dec] at post
  · exact ⟨n, c, v, by omega, by omega, step, av, fun k hk => (mem _).trans (out k hk), post⟩
  obtain ⟨pv, carr, high, low⟩ := post
  have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
  have bound : cv < 2 ^ 64 := lt_trans (PairedVerify.read_bound dec) (by decide)
  obtain ⟨u, vu, pos', ku⟩ := carry_run hc pv h3 bound carr high av.table (av.carries _ h3)
  have regU : RegsPreserved clob t u := reg.trans ku.1 (fun _ z => z) (by decide)
  have memU (q) : u.getMem q = t.getMem q := (ku.2 q).trans (mem q)
  dsimp only
  by_cases same : cv = target top gd.pos.lf3.val
  swap
  · rw [if_neg same] at pos' ⊢
    exact ⟨_, _, u, by omega, by omega, step.trans vu, keep u regU memU,
      fun k hk => (memU _).trans (out k hk), pos'⟩
  rw [if_pos same] at pos' ⊢
  dsimp only
  obtain ⟨y, ky, hky, uy, py, kyA⟩ := upper_run hc pos' (lf := gd.pos.lf3.val) (by omega)
    ((ku.1 _ (by decide)).trans high) ((ku.1 _ (by decide)).trans av.upper)
  have su := ku.trans kyA
  have regY : RegsPreserved clob t y := reg.trans su.1 (fun _ z => z) (by decide)
  have memY (q) : y.getMem q = t.getMem q := (su.2 q).trans (mem q)
  rw [← av.bans.banned]
  have bits {u'} (k : Alone v u') (base n : Nat) : Retry.bit u' base n = Retry.bit v base n := by
    rw [Retry.bit, Retry.cell, k.2]; rfl
  rw [bits ku] at py
  by_cases banned : Retry.bit v 0x10000 gd.pos.lf3.val = true
  · rw [if_pos banned] at py
    simp only [banned, Bool.true_or, if_true]
    exact ⟨_, _, y, by omega, by omega, (step.trans vu).trans uy, keep y regY memY,
      fun k hk => (memY _).trans (out k hk), py⟩
  rw [if_neg banned] at py
  obtain ⟨z, kz, hkz, yz, pz, kzA, key⟩ := lower_run hc py (a := gd.pos.lf3.val) (by omega) h2
    ((su.1 _ (by decide)).trans high) ((su.1 _ (by decide)).trans low) ((su.1 _ (by decide)).trans av.upper)
  have sz := su.trans kzA
  have regZ : RegsPreserved clob t z := reg.trans sz.1 (fun _ z => z) (by decide)
  have memZ (q) : z.getMem q = t.getMem q := (sz.2 q).trans (mem q)
  rw [bits su] at pz
  simp only [Bool.eq_false_iff.mpr banned, Bool.false_or]
  refine ⟨_, _, z, by omega, by omega, ((step.trans vu).trans uy).trans yz, keep z regZ memZ,
    fun k hk => (memZ _).trans (out k hk), ?_⟩
  split
  next b => rw [if_pos b] at pz; exact pz
  next b =>
    rw [if_neg b] at pz
    exact ⟨pz, key, (sz.1 _ (by decide)).trans (carr.trans (congrArg w same)),
      (sz.1 _ (by decide)).trans high, (sz.1 _ (by decide)).trans low⟩
theorem miss (h : p.Fits) (hc : At p.image pc) : Miss p pc := by
  intro sk msg top x fuel i j cache s t ans read bad
  obtain ⟨k,c,u,hk,b,step,live,_,post⟩ := run h hc read
  refine ⟨k,c,u,by omega,by omega,step,?_,live⟩
  unfold Verdict at post
  cases hd : PairedVerify.target (target top) ans with
  | none => rw [hd] at post; exact post
  | some gd =>
    rw [hd] at bad post
    exact (if_pos (show cache.banned gd.pos = true from bad)).mp post
theorem admitted (h : p.Fits) (hc : At p.image pc)
    (r : ReadAt p pc sk msg top x fuel i j cache s t ans)
    {gd : PairedVerify.Item} (ok : PairedVerify.target (target top) ans = some gd)
    (ban : cache.banned gd.pos = false) :
    ∃ k cyc u, k ≤ 60 ∧ cyc ≤ 82 ∧ Steps p.image t k cyc u ∧ u.pc = pc+408 ∧
      Live p u sk msg top x (fuel+1) i j cache ∧ HoutAt u ans ∧
      PairedVerify.read ans = some (gd,target top gd.pos.lf3.val) ∧
      u.getReg .x4 = w (512*gd.pos.lf3.val+gd.pos.lf2.val) ∧
      u.getReg .x11 = w (target top gd.pos.lf3.val) ∧ u.getReg .x12 = w gd.pos.lf3.val ∧
      u.getReg .x13 = w gd.pos.lf2.val := by
  obtain ⟨k,c,u,hk,b,step,live,out,post⟩ := run h hc r
  simp only [Verdict,ok,ban,Bool.false_eq_true,if_false] at post
  obtain ⟨pos,regs⟩ := post
  have jump := Sr.UO.Retry.jump hc.skipAt 120 rfl pos
  rw [BitVec.add_assoc] at jump
  refine ⟨_,_,_,by omega,by omega,step.trans jump,rfl,?_,out,?_,regs⟩
  · exact live.keep h (fun _ _ => rfl) (fun _ _ => rfl) live.suffixAt
  · unfold PairedVerify.target at ok
    rcases hd : PairedVerify.read ans with _ | ⟨g,cv⟩ <;> rw [hd] at ok
    · contradiction
    dsimp only at ok
    split at ok
    next e => cases ok; rw [e]
    next => contradiction
end Gate
namespace Fields
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
open ShrincsGolfCandidate.CodeW.Dig.M.Linked (finishCode)
open ShrincsGolfCandidate.CodeW.Dig.M.Linked.PairedPick (decodeHmsgFields_run)
def launch : List (BitVec 32) := [0x008000ef,0x11c0006f]
def start := launch ++ CodeW.Dig.M.Linked.CODE_decode_hmsg_fields
def sRanksNew : List (BitVec 32) := ranksCode.take 7 ++ [0xefdff06f#32]
theorem sRanksNew_len : sRanksNew.length = 8 := by decide +kernel
theorem sign_link_new {im : Image} (hu : CodeAt im 0x2558#64 Mid.Unpack.code)
    (r : CodeAt im 0x2640#64 sRanksNew) :
    CodeAt im (0x44cc#64 + 0xffffffffffffe174#64) (ranksCode.take 7) ∧
    Mid.Unpack.Link im (0x44cc#64 + 0xffffffffffffe174#64 + BitVec.ofNat 64 (4 * 7)) := by
  have n : sRanksNew.length = 8 := sRanksNew_len
  have a := CodeAt.sub r 0 7 (by rw [n]; decide)
  have b := CodeAt.sub r 7 1 (by rw [n])
  rw [show (0x2640#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x44cc#64 + 0xffffffffffffe174#64 from rfl] at a
  exact ⟨a, 0xefdff06f#32, 2096892#21, b, rfl, by change CodeAt im 0x2558#64 Mid.Unpack.code; exact hu⟩
def finish := finishCode ++ sRanksNew
structure At (im : Image) (pc : Word) : Prop where
  enter : CodeAt im (pc+408) launch
  body : CodeAt im (pc+416) CodeW.Dig.M.Linked.CODE_decode_hmsg_fields
  extra : CodeAt im (pc+416+0xffffffffffffe158#64) finishCode
  ranks : CodeAt im (pc+416+0xffffffffffffe174#64) sRanksNew
theorem placed {mid rest : List (BitVec 32)} (len : mid.length = 698)
    (hc : CodeAt im (pc+408) (start ++ (mid ++ rest))) (hfin : CodeAt im 0x2624#64 finish)
    (place : pc = 0x432c#64) :
    At im pc ∧ CodeAt im (pc+696) mid ∧ CodeAt im (pc+3488) rest := by
  obtain ⟨st,c⟩ := Fold91.split_code hc
  obtain ⟨a,b⟩ := Fold91.split_code st
  change CodeAt im (pc+408+8) _ at b
  change CodeAt im (pc+408+288) _ at c
  rw [BitVec.add_assoc] at b c
  obtain ⟨m,r⟩ := Fold91.split_code c
  unfold Fold91.next at r
  rw [len,BitVec.add_assoc] at r
  obtain ⟨d,e⟩ := Fold91.split_code hfin
  refine ⟨⟨a,b,?_,?_⟩,m,r⟩
  · rw [place]; exact d
  · rw [place]; exact e
theorem item_read {a : BitVec 256} {g : PairedVerify.Item} {c : Nat}
    (h : PairedVerify.read a = some (g,c)) :
    ∃ ha : CodeW.Paired.allowed a, Mid.item a ha = g := by
  unfold PairedVerify.read CodeW.Paired.decode at h
  split at h
  next ha =>
    exact ⟨ha,congrArg (fun q : PairedVerify.Item × Nat => q.1) (Option.some.inj h)⟩
  next => contradiction
theorem run (h : p.Fits) (hc : At p.image pc) (place : pc = 0x432c#64)
    (hp : s.pc = pc+408) (live : Live p s sk msg top x fuel i j cache)
    {gd : PairedVerify.Item} {c : Nat} (out : HoutAt s ans) (dec : PairedVerify.read ans = some (gd,c))
    (x12 : s.getReg .x12 = w gd.pos.lf3.val) (x13 : s.getReg .x13 = w gd.pos.lf2.val) :
    ∃ k cyc u, k ≤ 348 ∧ cyc ≤ 411 ∧ Steps p.image s k cyc u ∧ u.pc = pc+696 ∧
      Live p u sk msg top x fuel i j cache ∧ Mid.DigMem u gd := by
  have fetchAt : fetch p.image s = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc.enter 0 0x008000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have jump := Steps.of_jal_ra fetchAt
  rw [hp,BitVec.add_assoc,BitVec.add_assoc] at jump
  let v := (s.setReg .x1 (pc+412)).setPC (pc+416)
  change Steps p.image s 1 1 v at jump
  have rv : RegsPreserved [.x1] s v := by
    intro r hr
    rw [show v = _ from rfl,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _
      (by simpa [eq_comm] using hr)]
  have rel : pc + 416 = 0x44cc#64 := by rw [place]; rfl
  have rank := hc.ranks
  rw [rel] at rank
  obtain ⟨hr,hl⟩ := sign_link_new (p.codeAt_unpack h) rank
  rw [← rel] at hr hl
  obtain ⟨ha,rfl⟩ := item_read dec
  obtain ⟨t,k,cyc,hk,cc,body,⟨ret,regs,mem⟩,data⟩ := decodeHmsgFields_run
    (p := pc+416) hc.body hc.extra hr v rfl ans ha out hl
    ((rv _ (by decide)).trans x12) ((rv _ (by decide)).trans x13)
  have last : t.pc = pc+408+4 := by
    change t.pc = (pc+412) &&& ~~~1#64 at ret
    rw [← show pc+408+4 = pc+412 from BitVec.add_assoc pc 408 4] at ret
    have al := hc.enter.2.1
    rw [ret,bv_and_not_one_of_even (by rw [BitVec.toNat_add,show (4 : Word).toNat = 4 from rfl]; omega)]
  have endStep := Steps.of_j (show fetch p.image t = some (.base (.JAL .x0 284)) from
    (CodeAt.fetch_at hc.enter 1 0x11c0006f#32 rfl t last).trans rfl)
  rw [last,BitVec.add_assoc,BitVec.add_assoc] at endStep
  have same (q : Word) (hq : q.toNat < 0x10e0 ∨ 0x1578 ≤ q.toNat) : t.getMem q = s.getMem q :=
    mem q (by intro b hb; simp [CodeW.Dig.M.digestRange] at hb; rcases hb with rfl|rfl <;> omega)
  have lt : Live p t sk msg top x fuel i j cache := by
    refine live.keep h (rv.trans regs (by decide) (by decide)) (fun q hq => same q (by omega))
      ⟨fun l hl => (same _ ?_).trans (live.suffixAt.1 l hl),(same _ (by decide)).trans live.suffixAt.2⟩
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨_,_,_,by omega,by omega,(jump.trans body).trans endStep,rfl,?_,?_⟩
  · exact lt.keep h (fun _ _ => rfl) (fun _ _ => rfl) lt.suffixAt
  · have d := data
    exact ⟨d.pos,d.leaf,d.own0,d.uLog,d.leaves,d.owners,d.words⟩
end Fields
namespace Short
open Retry
def first : List (BitVec 32) := [0x0e0b3e03,0x009e5e93,0xf58cbf03,0x000c8f93]
def call1 : List (BitVec 32) := [0x018000ef#32]
def second : List (BitVec 32) := [0x000e0e93,0xf60cbf03,0x100c8f93]
def call2 : List (BitVec 32) := [0x008000ef#32]
def skip : List (BitVec 32) := [0x05c0006f#32]
def test : List (BitVec 32) := [0x000f0e63#32]
def read : List (BitVec 32) := [0xffff0f13,0x003f1313,0x01f30333,0x00033303,0xffd316e3]
def hit : List (BitVec 32) := [0x1280006f#32]
def retWord : List (BitVec 32) := [0x00008067#32]
def scanCode : List (BitVec 32) := test ++ (read ++ (hit ++ retWord))
def prepHoleSh : List (BitVec 32) := [
  0x00fa0137#32, 0x000a0437#32, 0x000a84b7#32, 0x00e00b13#32, 0x003b1313#32, 0x000013b7#32,
  0x006382b3#32, 0x4002b983#32, 0x4802b903#32, 0x945fe06f#32,
  0x54d58c63#32, 0x0005b023#32, 0x00858593#32, 0xff5ff06f#32]
def code := first ++ (call1 ++ (second ++ (call2 ++ (skip ++ (scanCode ++ prepHoleSh)))))
def reject : List (BitVec 32) := [0x001a8a93, 0xff1a8313, 0xc00312e3]
def endFail : List (BitVec 32) := [0xc19ff06f]
shrincs_block testBlock := symRun {} test 0x1000#64 1
shrincs_block readBlock := symRun {} read 0x1000#64 5
shrincs_block firstBlock := symRun {} first 0x1000#64 4
shrincs_block secondBlock := symRun {} second 0x1000#64 3
shrincs_block rejectBlock := symRun {} reject 0x1000#64 3
def Preserved (s t : MachineState) : Prop :=
  RegsPreserved [.x6,.x30] s t ∧ ∀ q, t.getMem q = s.getMem q
structure At (im : Image) (pc : Word) : Prop where
  head : CodeAt im (pc+696) first
  c1 : CodeAt im (pc+712) call1
  more : CodeAt im (pc+716) second
  c2 : CodeAt im (pc+728) call2
  skipAt : CodeAt im (pc+732) skip
  scanAt : CodeAt im (pc+736) scanCode
  prepAt : CodeAt im (pc+768) prepHoleSh
theorem placed (hc : CodeAt im (pc+696) code) : At im pc := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+696+16) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨c,b⟩ := Fold91.split_code b
  change CodeAt im (pc+712+4) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨d,b⟩ := Fold91.split_code b
  change CodeAt im (pc+716+12) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨e,b⟩ := Fold91.split_code b
  change CodeAt im (pc+728+4) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨f,b⟩ := Fold91.split_code b
  change CodeAt im (pc+732+4) _ at b; rw [BitVec.add_assoc] at b
  obtain ⟨g,h⟩ := Fold91.split_code b
  change CodeAt im (pc+736+32) _ at h; rw [BitVec.add_assoc] at h
  exact ⟨a,c,d,e,f,g,h⟩
theorem test_run (hc : CodeAt im pc test) (hp : s.pc = pc) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then pc+28 else pc+4) ∧
      RegsPreserved [] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc testBlock rfl hc s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,testBlock.res,E.eval,CmpOp.eval,beq_iff_eq]
  split
  · exact bv_reloc_pc0 pc 28
  · exact bv_reloc_pc0 pc 4
theorem read_run (hc : CodeAt im (pc+4) read) (hp : s.pc = pc+4)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n < 26)
    (len : s.getReg .x30 = w (n+1)) (ptr : s.getReg .x31 = w start) :
    ∃ t, Steps im s 5 5 t ∧
      t.pc = (if cell s (start+8*n) = s.getReg .x29 then pc+24 else pc) ∧
      t.getReg .x30 = w n ∧ Preserved s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len,w,w,← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : ((s.getReg .x30 + 18446744073709551615#64) <<< 3) + s.getReg .x31 =
      w (start+8*n) := by
    rw [dec,ptr,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,w]
    congr 1; omega
  refine ⟨_,symRun_reloc readBlock rfl hc s hp ?_,?_,dec,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,readBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getMem (((s.getReg .x30 + 18446744073709551615#64) <<< 3) + s.getReg .x31)
        != s.getReg .x29 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    rw [addr]
    change (if cell s (start+8*n) != s.getReg .x29 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    simp only [bne_iff_ne,ne_eq,ite_not]
    split
    · exact bv_reloc_off pc 4 4116 24 rfl
    · exact (bv_reloc_off pc 4 4092 0 rfl).trans (BitVec.add_zero _)
theorem scan_loop (hc : CodeAt im pc scanCode) (hp : s.pc = pc)
    {start n : Nat} (base : start = 0x18100 ∨ start = 0x18200) (hn : n ≤ 26)
    (len : s.getReg .x30 = w n) (ptr : s.getReg .x31 = w start) :
    ∃ t k, k ≤ 6*n+1 ∧ Steps im s k k t ∧ Preserved s t ∧
      t.pc = (if (scan s (fun i => start+8*i) (s.getReg .x29) n).isSome then pc+24 else pc+28) := by
  obtain ⟨testAt,rest1⟩ := Fold91.split_code hc
  change CodeAt im (pc+4) (read ++ (hit ++ retWord)) at rest1
  obtain ⟨readAt,_⟩ := Fold91.split_code rest1
  induction n generalizing s with
  | zero =>
    obtain ⟨v,st,pos,reg,mem⟩ := test_run testAt hp
    rw [len,if_pos rfl] at pos
    exact ⟨_,1,le_rfl,st,⟨reg.mono (by decide),mem⟩,pos⟩
  | succ n ih =>
    obtain ⟨v,st,pos,reg,mem⟩ := test_run testAt hp
    rw [len,if_neg (by rw [← BitVec.toNat_inj,w,bv_ofNat_toNat_of_lt (by omega),show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u,vu,pu,rem,ku⟩ := read_run readAt pos base hn
      ((reg _ (by decide)).trans len) ((reg _ (by decide)).trans ptr)
    have su : Preserved s u := ⟨reg.trans ku.1 (by decide) (by decide),fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (start+8*n) = cell s (start+8*n) from mem _,reg _ (by decide)] at pu
    rw [scan]
    split
    next eq =>
      rw [if_pos eq] at pu
      exact ⟨_,_,by omega,st.trans vu,su,pu⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z,k,hk,uz,kz,pz⟩ := ih pu (by omega) rem ((su.1 _ (by decide)).trans ptr)
      refine ⟨_,_,by omega,(st.trans vu).trans uz,
        ⟨su.1.trans kz.1 (by decide) (by decide),fun q => (kz.2 q).trans (su.2 q)⟩,?_⟩
      have same (n) : scan u (fun i => start+8*i) (s.getReg .x29) n =
          scan s (fun i => start+8*i) (s.getReg .x29) n := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [scan,cell,su.2,ih]; rfl
      rw [su.1 _ (by decide),same] at pz
      exact pz
theorem scan_call (hc : CodeAt im (pc+736) scanCode) (hp : t.pc = pc+736)
    (same : ∀ q, t.getMem q = s.getMem q) {start addr key : Nat}
    (base : start = 0x18100 ∨ start = 0x18200) (hn : (cell s addr).toNat ≤ 26)
    (x29 : t.getReg .x29 = w key) (len : t.getReg .x30 = cell s addr) (ptr : t.getReg .x31 = w start)
    {ret : Word} (x1 : t.getReg .x1 = ret) (heven : ret.toNat % 2 = 0) :
    ∃ u k, k ≤ 158 ∧ Steps im t k k u ∧ Preserved t u ∧
      u.pc = (if lowerHit s addr start key then pc+1056 else ret) := by
  obtain ⟨u,k,hk,step,fr,pos⟩ := scan_loop hc hp base hn
    (by rw [len,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]) ptr
  have eq (n) : scan t (fun i => start+8*i) (w key) n =
      scan s (fun i => start+8*i) (w key) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [scan,cell,same,ih]; rfl
  rw [x29,eq] at pos
  have cHit : CodeAt im (pc+736+24) hit := CodeAt.sub hc 6 1 (by decide)
  have cRet : CodeAt im (pc+736+28) retWord := CodeAt.sub hc 7 1 (by decide)
  change u.pc = (if lowerHit s addr start key = true then pc+736+24 else pc+736+28) at pos
  by_cases hh : lowerHit s addr start key = true
  · rw [if_pos hh] at pos ⊢
    have jmp := Sr.UO.Retry.jump cHit 296 rfl pos
    rw [BitVec.add_assoc, BitVec.add_assoc] at jmp
    exact ⟨_, k+1, by omega, step.trans jmp, fr, rfl⟩
  · rw [if_neg hh] at pos ⊢
    have retStep := Steps.of_ret cRet 0 rfl u (pos.trans (BitVec.add_zero _).symm)
    have hpc : (u.setPC (u.getReg .x1 &&& ~~~1#64)).pc = ret := by
      change u.getReg .x1 &&& ~~~1#64 = ret
      rw [(fr.1 .x1 (by decide)).trans x1, bv_and_not_one_of_even heven]
    exact ⟨_, k+1, by omega, step.trans retStep,
      ⟨fun r hr => MachineState.getReg_setPC.trans (fr.1 r hr), fun q => fr.2 q⟩, hpc⟩
theorem pos_lt (p : HTPos) : p.nat < 2 ^ 64 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat
  omega
theorem one_run (hc : At im pc) (hp : s.pc = pc+696)
    (a : Live p s sk msg top x fuel i j cache) {gd : PairedVerify.Item} (d : Mid.DigMem s gd) :
    ∃ t k, k ≤ 163 ∧ Steps im s k k t ∧ RegsPreserved clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.getReg .x28 = w gd.pos.nat ∧
      t.pc = (if lowerHit s 0x18058 0x18100 (htTree 0 gd.pos.nat) then pc+1056 else pc+716) := by
  have step := symRun_reloc firstBlock rfl hc.head s hp (by
    simp only [Result.obligs,firstBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.base,a.short]
    decide)
  have size := a.bans.count
  replace size : j ≤ 26 := size.trans (by decide)
  have len := a.bans.b1.1
  have hn : (cell s 0x18058).toNat ≤ 26 := by
    rw [a.bans.b1.2.1,bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := firstBlock.res.st.toState s (firstBlock.res.pc.eval s + (pc+696-0x1000#64))
  change Steps im s 4 4 v at step
  have pos : v.pc = pc+712 := bv_reloc_off pc 696 4112 712 rfl
  have fJal : fetch im v = some (.base (.JAL .x1 24)) :=
    (CodeAt.fetch_at hc.c1 0 0x018000ef#32 rfl v (pos.trans (BitVec.add_zero _).symm)).trans rfl
  have jStep := Steps.of_jal_ra fJal
  rw [pos, BitVec.add_assoc, BitVec.add_assoc] at jStep
  let v2 := (v.setReg .x1 (pc+716)).setPC (pc+736)
  change Steps im v 1 1 v2 at jStep
  have rv2 : RegsPreserved [.x1] v v2 := fun r hr => by
    rw [show v2 = _ from rfl, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr)]
  have p28 : v2.getReg .x28 = w gd.pos.nat := by
    rw [rv2 .x28 (by decide)]
    change s.getMem (s.getReg .x22 + 224#64) = _
    rw [a.base]; exact d.pos
  have key : v2.getReg .x29 = w (htTree 0 gd.pos.nat) := by
    rw [rv2 .x29 (by decide)]
    change v.getReg .x28 >>> 9 = _
    have vp28 : v.getReg .x28 = w gd.pos.nat := by change s.getMem (s.getReg .x22 + 224#64) = _; rw [a.base]; exact d.pos
    rw [vp28,w,bv_shr_ofNat_eq _ _ (pos_lt gd.pos)]; rfl
  have cnt : v2.getReg .x30 = cell s 0x18058 := by
    rw [rv2 .x30 (by decide)]
    change s.getMem (s.getReg .x25 + 18446744073709551448#64) = _
    rw [a.short]; rfl
  have ptr : v2.getReg .x31 = w 0x18100 := (rv2 .x31 (by decide)).trans a.short
  have hev : (pc+716).toNat % 2 = 0 := by have := hc.more.2.1; omega
  obtain ⟨t,k,hk,st,fr,last⟩ := scan_call (t := v2) hc.scanAt rfl (s := s) (fun _ => rfl)
    (Or.inl rfl) hn key cnt ptr rfl hev
  have rv : RegsPreserved clob s v := SymState.regsPreserved rfl s _
  have rsv2 : RegsPreserved clob s v2 := rv.trans rv2 (fun _ z => z) (by decide)
  exact ⟨_,_,by omega,(step.trans jStep).trans st,rsv2.trans fr.1 (fun _ z => z) (by decide),fr.2,
    (fr.1 _ (by decide)).trans p28,last⟩
theorem zero_run (hc : At im pc) (hp : t.pc = pc+716)
    (a : Live p s sk msg top x fuel i j cache) {key : Nat} (x28 : t.getReg .x28 = w key)
    (reg : RegsPreserved clob s t) (same : ∀ q, t.getMem q = s.getMem q) :
    ∃ u k, k ≤ 162 ∧ Steps im t k k u ∧ RegsPreserved clob s u ∧
      (∀ q, u.getMem q = s.getMem q) ∧
      u.pc = (if lowerHit s 0x18060 0x18200 key then pc+1056 else pc+732) := by
  have short := (reg .x25 (by decide)).trans a.short
  have step := symRun_reloc secondBlock rfl hc.more t hp (by
    simp only [Result.obligs,secondBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,short]
    decide)
  have size : j ≤ 26 := a.bans.count.trans (by decide)
  have len := a.bans.b0.1
  have hn : (cell s 0x18060).toNat ≤ 26 := by
    rw [a.bans.b0.2.1,bv_ofNat_toNat_of_lt (by omega)]; omega
  let v := secondBlock.res.st.toState t (secondBlock.res.pc.eval t + (pc+716-0x1000#64))
  change Steps im t 3 3 v at step
  have pos : v.pc = pc+728 := bv_reloc_off pc 716 4108 728 rfl
  have fJal : fetch im v = some (.base (.JAL .x1 8)) :=
    (CodeAt.fetch_at hc.c2 0 0x008000ef#32 rfl v (pos.trans (BitVec.add_zero _).symm)).trans rfl
  have jStep := Steps.of_jal_ra fJal
  rw [pos, BitVec.add_assoc, BitVec.add_assoc] at jStep
  let v2 := (v.setReg .x1 (pc+732)).setPC (pc+736)
  change Steps im v 1 1 v2 at jStep
  have rv2 : RegsPreserved [.x1] v v2 := fun r hr => by
    rw [show v2 = _ from rfl, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by simpa [eq_comm] using hr)]
  have cnt : v2.getReg .x30 = cell s 0x18060 := by
    rw [rv2 .x30 (by decide)]
    change t.getMem (t.getReg .x25 + 18446744073709551456#64) = _
    rw [short,same]; rfl
  have ptr : v2.getReg .x31 = w 0x18200 := by
    rw [rv2 .x31 (by decide)]
    change t.getReg .x25 + 256#64 = _
    rw [short]; rfl
  have v2_29 : v2.getReg .x29 = w key := by
    rw [rv2 .x29 (by decide)]; exact x28
  have hev : (pc+732).toNat % 2 = 0 := by have := hc.skipAt.2.1; omega
  obtain ⟨u,k,hk,st,fr,last⟩ := scan_call (t := v2) hc.scanAt rfl (s := s) same
    (Or.inr rfl) hn v2_29 cnt ptr rfl hev
  have rv : RegsPreserved clob t v := SymState.regsPreserved rfl t _
  have rtv2 : RegsPreserved clob t v2 := rv.trans rv2 (fun _ z => z) (by decide)
  exact ⟨_,_,by omega,(step.trans jStep).trans st,
    reg.trans (rtv2.trans fr.1 (c := clob) (fun _ z => z) (by decide)) (fun _ z => z) (fun _ z => z),
    fun q => (fr.2 q).trans (same q),last⟩
theorem route (hc : At im pc) (hp : s.pc = pc+696)
    (a : Live p s sk msg top x fuel i j cache) {gd : PairedVerify.Item} (d : Mid.DigMem s gd) :
    ∃ t k, k ≤ 326 ∧ Steps im s k k t ∧ RegsPreserved clob s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.pc = (if cache.failed gd.pos then pc+1056 else pc+824) := by
  obtain ⟨v,k,hk,step,rv,mv,key,pos⟩ := one_run hc hp a d
  rw [← a.bans.failed]
  split at pos
  next b =>
    rw [b,Bool.true_or,if_pos rfl]
    exact ⟨_,_,by omega,step,rv,mv,pos⟩
  next b =>
    rw [Bool.eq_false_iff.mpr b,Bool.false_or]
    obtain ⟨u,n,hn,tail,ru,mu,last⟩ := zero_run hc pos a key rv mv
    split at last
    next f =>
      rw [if_pos f]
      exact ⟨_,_,by omega,step.trans tail,ru,mu,last⟩
    next f =>
      rw [if_neg f]
      have jmp := Sr.UO.Retry.jump hc.skipAt 92 rfl last
      rw [BitVec.add_assoc] at jmp
      exact ⟨_,_,by omega,(step.trans tail).trans jmp,ru,mu,rfl⟩
theorem reject_run (hRej : CodeAt im (pc+1056) reject) (hp : s.pc = pc+1056) (cap : j ≤ REJ_CAP)
    (x21 : s.getReg .x21 = w j) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if j+1 > REJ_CAP then pc+1068 else pc+44) ∧
      t.getReg .x21 = w (j+1) ∧ RegsPreserved [.x6,.x21] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x21 + 1#64 = w (j+1) := by rw [x21]; exact bv_ofNat_add _ 1
  have eq : s.getReg .x21 + 1#64 + 18446744073709551601#64 = 0#64 ↔ j+1 > REJ_CAP := by
    change j ≤ 14 at cap
    rw [inc,← BitVec.toNat_inj,BitVec.toNat_add,w,bv_ofNat_toNat_of_lt (by omega)]
    change (j+1+18446744073709551601) % 2^64 = 0 ↔ j+1 > 14
    omega
  refine ⟨_,symRun_reloc rejectBlock rfl hRej s hp trivial,?_,inc,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,rejectBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  rw [BitVec.add_assoc] at eq
  change s.getReg .x21 + 18446744073709551602#64 = 0#64 ↔ _ at eq
  simp only [eq]
  split
  · exact bv_reloc_off pc 1056 4108 1068 rfl
  · exact bv_reloc_off pc 1056 3084 44 rfl
theorem stale_run (hRej : CodeAt p.image (pc+1056) reject) (hEnd : CodeAt p.image (pc+1068) endFail)
    (hFail : CodeAt p.image (pc+68) Release.fail) (hp : s.pc = pc+1056) (cap : j ≤ REJ_CAP)
    (a : Live p s sk msg top x fuel i j cache) :
    ∃ t k, k ≤ 6 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc+44 ∧ Live p t sk msg top x fuel i (j+1) cache := by
  obtain ⟨v,run,pos,cnt,reg,mem⟩ := reject_run hRej hp cap a.rejected
  split at pos
  next b =>
    have jmp := Sr.UO.Retry.jump hEnd (-1000) rfl pos
    obtain ⟨u,vu,exit,service,status⟩ := Release.failure hFail (show (v.setPC (pc+1068 + signExtend21 (-1000))).pc = pc+68 from by
      change pc+1068+signExtend21 (-1000) = pc+68
      rw [BitVec.add_assoc]; congr 1)
    refine ⟨_,_,le_rfl,(run.trans jmp).trans vu,?_⟩
    rw [if_pos b]
    exact ⟨exit,service,status,fun _ e => nomatch e⟩
  next b =>
    refine ⟨_,_,by decide,run,?_⟩
    rw [if_neg b]
    have old := same_bans mem a.bans
    have bans : PrefixAt v (j+1) cache := by
      refine ⟨by omega,old.b3,old.b2,⟨old.b1.1.trans (by omega),old.b1.2⟩,
        ⟨old.b0.1.trans (by omega),old.b0.2⟩,fun l hl => ?_⟩
      exact ⟨(old.win l hl).1.trans (by omega),(old.win l hl).2⟩
    refine ⟨pos,⟨⟨fun i hi => (mem _).trans (a.inp.1 i hi),fun i hi => (mem _).trans (a.inp.2.1 i hi),
      fun i hi => (mem _).trans (a.inp.2.2.1 i hi),fun i hi => (mem _).trans (a.inp.2.2.2 i hi)⟩,
      Release.pair (s := s) (a := 0x20000) (b := 0x20000) (by decide) (fun _ _ => mem _) a.heap,
      a.saves.keep fun q _ _ => mem q,bans,fun lf hl => (mem _).trans (a.carries lf hl),
      ⟨fun i hi => (mem _).trans (a.suffixAt.1 i hi),(mem _).trans a.suffixAt.2⟩,?_,
      (reg _ (by decide)).trans a.stack,(reg _ (by decide)).trans a.remaining,cnt,
      (reg _ (by decide)).trans a.base,(reg _ (by decide)).trans a.upper,
      (reg _ (by decide)).trans a.lower,(reg _ (by decide)).trans a.short,
      (reg _ (by decide)).trans a.table⟩⟩
    unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide)]
    exact a.salt
end Short
def tail (mid rest : List (BitVec 32)) :=
  Gate.code ++ (Fields.start ++ ((Short.code ++ mid) ++ rest))
structure At (im : Image) (pc : Word) : Prop where
  gate : Gate.At im pc
  fields : Fields.At im pc
  checks : Short.At im pc
theorem linked {mid rest : List (BitVec 32)} (len : mid.length = 666)
    (hc : CodeAt im (pc+116) (tail mid rest)) (hfin : CodeAt im 0x2624#64 Fields.finish)
    (place : pc = 0x432c#64) :
    At im pc ∧ CodeAt im (pc+824) mid ∧ CodeAt im (pc+3488) rest := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  change CodeAt im (pc+116+292) _ at b
  rw [BitVec.add_assoc] at b
  obtain ⟨f,c,r⟩ := Fields.placed
    (by rw [List.length_append,show Short.code.length = 32 from rfl,len]) b hfin place
  obtain ⟨d,m⟩ := Fold91.split_code c
  change CodeAt im (pc+696+128) _ at m
  rw [BitVec.add_assoc] at m
  exact ⟨⟨Gate.placed a,f,Short.placed d⟩,m,r⟩
def Fresh (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache} {s : MachineState} {gd : PairedVerify.Item},
    CacheRange top.cache → i+(fuel+1) = M_FTS → j ≤ REJ_CAP → s.pc = pc+824 →
    Live p s sk msg top x (fuel+1) i j cache → Mid.DigMem s gd →
    cache.banned gd.pos = false → cache.failed gd.pos = false →
    SimRun p.image s (pairedAttempt searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (SG_TRY-730) fun u y c =>
        c.cycles ≤ SG_TRY-730 ∧ match y with
          | .inr sig => Done p.image u (some sig)
          | .inl cache' =>
            if j+1 > REJ_CAP then Done p.image u none
            else u.pc = pc+44 ∧ Live p u sk msg top x (fuel+1) i (j+1) cache'
theorem attempt_of_fresh (h : p.Fits) (hc : At p.image pc)
    (hRej : CodeAt p.image (pc+1056) Short.reject) (hEnd : CodeAt p.image (pc+1068) Short.endFail)
    (hFail : CodeAt p.image (pc+68) Release.fail) (place : pc = 0x432c#64) (fresh : Fresh p pc) :
    Attempt p pc := by
  intro sk msg top x fuel i j cache s t ans gd range r dec ban
  obtain ⟨k,c,u,hk,b,gate,pos,live,out,dig,_,_,high,low⟩ := Gate.admitted h hc.gate r dec ban
  obtain ⟨l,d,v,hl,e,fields,pv,lv,dg⟩ := Fields.run h hc.fields place pos live out dig high low
  obtain ⟨z,n,hn,short,reg,mem,last⟩ := Short.route hc.checks pv lv dg
  have lz := lv.keep h reg (fun q _ => mem q) ⟨fun i hi =>
    (mem _).trans (lv.suffixAt.1 i hi),(mem _).trans lv.suffixAt.2⟩
  have pre := (gate.trans fields).trans short
  have room : 736 ≤ SG_TRY := by decide
  cases failed : cache.failed gd.pos with
  | true =>
    rw [failed,if_pos rfl] at last
    obtain ⟨w,m,hm,st,result⟩ := Short.stale_run hRej hEnd hFail last r.cap lz
    have eq : pairedAttempt searchP (againU fullUP) (skSeedOf sk) top (saltAt (saltSeed x) i) gd cache =
        pure (.inl cache) := by simp only [pairedAttempt,failed,if_true]
    rw [eq]
    refine (SimRun.of_steps_val _ (pre.trans st)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by dsimp only; omega,result⟩
  | false =>
    rw [failed,if_neg (by decide)] at last
    have keep : Mid.DigMem z gd := ⟨(mem _).trans dg.pos,fun l hl => (mem _).trans (dg.leaf l hl),
      (mem _).trans dg.own0,(mem _).trans dg.uLog,fun l hl => (mem _).trans (dg.leaves l hl),
      fun l hl => (mem _).trans (dg.owners l hl),fun l => (mem _).trans (dg.words l)⟩
    refine (SimRun.steps_then pre (fresh range r.total r.cap last lz keep ban failed)).conseq (by omega) ?_
    rintro _ _ _ ⟨a,⟨cost,post⟩,_,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,post⟩
end Survive.Loop
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Winner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open Ntt.Pass (w)
open Starts (Parts Matrix)
open Retry
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def loadLShiftBody : List (BitVec 32) :=
  [0x0001a237#32, 0x04023283#32, 0x00329313#32, 0x00530333#32, 0x0012b393#32,
   0x40730333#32, 0x00a30313#32, 0x00001237#32, 0x0e023903#32, 0x00695933#32]
def loadLShift : List (BitVec 32) := loadLShiftBody ++ [0x00008067#32]
def loadHdrBody : List (BitVec 32) :=
  [0x00329313#32, 0x00620233#32, 0x0e823983#32, 0x00018237#32, 0x00620233#32,
   0x04023f03#32, 0x000213b7#32, 0x00829f93#32, 0x00ba0337#32, 0x006f8fb3#32]
def loadHdr : List (BitVec 32) := [0xfd5ff0ef#32] ++ (loadHdrBody ++ [0x000e0067#32])
def testStage : List (BitVec 32) := [0x020f0263#32]
def read : List (BitVec 32) := [0xffff0f13,0x027f0a33,0x01fa0a33,0x000a3303,0xff2316e3]
def probe := testStage ++ read
def activeCode : List (BitVec 32) := [0x20c000ef#32] ++ [0x000400e7#32]
def stageCode : List (BitVec 32) := [0xfd1ffe6f#32] ++ probe ++ activeCode ++ [0xf39ff06f#32]
theorem loadLShift_length : loadLShift.length = 11 := rfl
theorem loadHdr_length : loadHdr.length = 12 := rfl
theorem stageCode_length : stageCode.length = 10 := rfl
shrincs_block lshiftBlk := symRun {} loadLShiftBody 0x47f0#64 10
shrincs_block lhdrBlk := symRun {} loadHdrBody 0x4820#64 10
shrincs_block testStageBlk := symRun {} testStage 0x4850#64 1
shrincs_block rd := symRun {} read 0x1000#64 5
variable {im : Image} {pc : Word} {s t : MachineState} {gd : PairedVerify.Item}
    {cache : PrefixCache} {j : Nat} {l : Fin 3} {n tree : Nat}
theorem loadLShift_run (hc : CodeAt im 0x47f0 loadLShift) (hp : s.pc = 0x47f0)
    (tag : s.getMem 0x1a040 = w l.val) (pos : s.getMem 0x10e0 = w gd.pos.nat) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x4 = 0x1000 ∧ t.getReg .x5 = w l.val ∧
      t.getReg .x7 = w (if l.val = 0 then 1 else 0) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      RegsPreserved [.x4,.x5,.x6,.x7,.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hb, hr⟩ := Fold91.split_code hc
  change CodeAt im 0x4818 [0x00008067#32] at hr
  have st1 := symRun_sound lshiftBlk hb s hp (by
    change s.getReg .x1 = 0x47cc → s.getMem 0x1a040 ∈ [0,1,2,3]
    intro _
    rw [tag]
    rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 by omega) with h|h|h <;> rw [h] <;> decide)
  set u := lshiftBlk.res.toState s with hu
  have st2 := Steps.of_ret hr 0 rfl u (by rw [hu, Result.toState_pc]; rfl)
  have r1 : RegsPreserved [.x4,.x5,.x6,.x7,.x18] s u := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hret : u.getReg .x1 = s.getReg .x1 := r1 .x1 (by decide)
  rw [hret] at st2
  have tag' : s.getMem 0x1a040#64 = w l.val := tag
  have pos' : s.getMem 0x10e0#64 = w gd.pos.nat := pos
  refine ⟨_, st1.trans st2, rfl, rfl, ?_, ?_, ?_, r1, m1⟩
  · change s.getMem 0x1a040#64 = w l.val; exact tag'
  · simp only [MachineState.getReg_setPC, u, Result.toState_getReg, lshiftBlk.res, RegFile.get, E.eval, BinOp.eval, tag']
    fin_cases l <;> decide
  · simp only [MachineState.getReg_setPC, u, Result.toState_getReg, lshiftBlk.res, RegFile.get, E.eval, BinOp.eval, tag', pos']
    fin_cases l
    · change w gd.pos.nat >>> 9 = w (htTree 0 gd.pos.nat)
      rw [w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
    · change w gd.pos.nat >>> 19 = w (htTree 1 gd.pos.nat)
      rw [w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
    · change w gd.pos.nat >>> 28 = w (htTree 2 gd.pos.nat)
      rw [w, bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
theorem loadHdr_run (hls : CodeAt im 0x47f0 loadLShift) (hh : CodeAt im 0x481c loadHdr)
    (hp : s.pc = 0x481c) (tag : s.getMem 0x1a040 = w l.val) (dg : Mid.DigMem s gd) :
    ∃ t, Steps im s 23 23 t ∧ t.pc = (s.getReg .x28 &&& ~~~1#64) ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x4 = w (0x18000 + 8 * l.val) ∧ t.getReg .x5 = w l.val ∧
      t.getReg .x7 = w 0x21000 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getReg .x19 = w (gd.pos.leafAt l) ∧ t.getReg .x30 = cell s (0x18040 + 8 * l.val) ∧
      t.getReg .x31 = w (recordAt l 0) := by
  obtain ⟨hc1, r⟩ := Fold91.split_code hh
  change CodeAt im 0x4820 _ at r
  obtain ⟨hb, hr⟩ := Fold91.split_code r
  change CodeAt im 0x4848 [0x000e0067#32] at hr
  have fj : fetch im s = some (.base (.JAL .x1 0x1fffd4#21)) :=
    (CodeAt.fetch_at hc1 0 0xfd5ff0ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have s1 := Steps.of_jal_ra fj
  set u1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1fffd4#21) with hu1
  have p1 : u1.pc = 0x47f0 := by rw [hu1]; change s.pc + signExtend21 0x1fffd4#21 = _; rw [hp]; rfl
  have ra1 : u1.getReg .x1 &&& ~~~1#64 = 0x4820 := by rw [hu1, jal_getReg_x1, hp]; rfl
  obtain ⟨u2, s2, p2, x4_2, x5_2, _, x18_2, r2, m2⟩ := loadLShift_run hls p1 tag dg.pos
  rw [ra1] at p2
  have hob : lhdrBlk.res.obligs u2 := by
    simp only [Result.obligs, lhdrBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x4_2, x5_2]
    fin_cases l <;> decide
  have s3 := symRun_sound lhdrBlk hb u2 p2 hob
  set u3 := lhdrBlk.res.toState u2 with hu3
  have p3 : u3.pc = 0x4848 := by rw [hu3, Result.toState_pc]; rfl
  have r3 : RegsPreserved [.x4,.x6,.x7,.x19,.x30,.x31] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have fr : fetch im u3 = some (.base (.JALR .x0 .x28 0#12)) :=
    (CodeAt.fetch_at hr 0 0x000e0067#32 rfl u3 (p3.trans (BitVec.add_zero _).symm)).trans rfl
  have s4 : Steps im u3 1 1 (u3.setPC (u3.getReg .x28 &&& ~~~1#64)) :=
    Steps.step fr (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]) (Steps.refl _)
  have x28_3 : u3.getReg .x28 = s.getReg .x28 :=
    (r3 .x28 (by decide)).trans ((r2 .x28 (by decide)).trans (jal_getReg_ne _ _ _ (by decide)))
  rw [x28_3] at s4
  have leaf := dg.leaf l (by omega)
  refine ⟨_, ((s1.trans s2).trans s3).trans s4, rfl,
    (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans (jal_getReg_ne _ _ _ (by decide))),
    fun a => (m3 a).trans (m2 a), ?_, (r3 .x5 (by decide)).trans x5_2, rfl,
    (r3 .x18 (by decide)).trans x18_2, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg_setPC, u3, Result.toState_getReg, lhdrBlk.res, RegFile.get, E.eval, BinOp.eval, x5_2]
    fin_cases l <;> decide
  · simp only [MachineState.getReg_setPC, u3, Result.toState_getReg, lhdrBlk.res, RegFile.get, E.eval, BinOp.eval, x4_2, x5_2, m2]
    fin_cases l <;> exact leaf
  · simp only [MachineState.getReg_setPC, u3, Result.toState_getReg, lhdrBlk.res, RegFile.get, E.eval, BinOp.eval, x5_2, m2]
    fin_cases l <;> rfl
  · simp only [MachineState.getReg_setPC, u3, Result.toState_getReg, lhdrBlk.res, RegFile.get, E.eval, BinOp.eval, x5_2]
    fin_cases l <;> decide
def changed := [Reg.x6,.x20,.x30]
def Keep (s t : MachineState) := RegsPreserved changed s t ∧ ∀ q, t.getMem q = s.getMem q
theorem testStage_run (hc : CodeAt im 0x4850 testStage) (hp : s.pc = 0x4850) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then 0x4874 else 0x4854) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_sound testStageBlk hc s hp trivial, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, testStageBlk.res, E.eval, CmpOp.eval, beq_iff_eq]; rfl
theorem read_run (hc : CodeAt im (pc+4) read) (hp : s.pc = pc+4)
    (hn : n < 26) (len : s.getReg .x30 = w (n+1)) (ptr : s.getReg .x31 = w (recordAt l 0))
    (stride : s.getReg .x7 = w 0x21000) :
    ∃ t, Steps im s 5 8 t ∧
      t.pc = (if cell s (recordAt l n) = s.getReg .x18 then pc+24 else pc) ∧
      t.getReg .x30 = w n ∧ t.getReg .x20 = w (recordAt l n) ∧ Keep s t := by
  have dec : s.getReg .x30 + 18446744073709551615#64 = w n := by
    rw [len,w,w,← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  have addr : (s.getReg .x30 + 18446744073709551615#64) * s.getReg .x7 + s.getReg .x31 =
      w (recordAt l n) := by
    rw [dec,stride,ptr,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1
    unfold recordAt base SFit.retry
    omega
  refine ⟨_,symRun_reloc rd rfl hc s hp ?_,?_,dec,addr,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,rd.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [addr]
    unfold recordAt base SFit.retry
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · change (if s.getMem ((s.getReg .x30 + 18446744073709551615#64) * s.getReg .x7 + s.getReg .x31)
        != s.getReg .x18 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    rw [addr]
    change (if cell s (recordAt l n) != s.getReg .x18 then 4092#64 else 4116#64) + (pc+4-0x1000) = _
    simp only [bne_iff_ne,ne_eq,ite_not]
    split
    · exact bv_reloc_off pc 4 4116 24 rfl
    · exact (bv_reloc_off pc 4 4092 0 rfl).trans (BitVec.add_zero _)
def ExitAt (l : Fin 3) (t : MachineState) : Option Nat → Prop
  | none => t.pc = 0x4874
  | some i => t.pc = 0x4868 ∧ t.getReg .x20 = w (recordAt l i)
theorem scan_run (hc : CodeAt im 0x4850 probe) (hp : t.pc = 0x4850)
    (same : ∀ a, t.getMem a = s.getMem a) (hn : n ≤ 26)
    (key : t.getReg .x18 = w tree) (len : t.getReg .x30 = w n)
    (ptr : t.getReg .x31 = w (recordAt l 0)) (stride : t.getReg .x7 = w 0x21000) :
    ∃ u k c, k ≤ 6*n+1 ∧ c ≤ 9*n+1 ∧ Steps im t k c u ∧ Keep t u ∧
      ExitAt l u (scan s (recordAt l) (w tree) n) := by
  obtain ⟨testAt,readAt⟩ := Fold91.split_code hc
  induction n generalizing t with
  | zero =>
    obtain ⟨v,st,pos,reg,mem⟩ := testStage_run testAt hp
    rw [len,if_pos rfl] at pos
    exact ⟨_,1,1,le_rfl,le_rfl,st,⟨reg.mono (by decide),mem⟩,pos⟩
  | succ n ih =>
    obtain ⟨v,st,pos,reg,mem⟩ := testStage_run testAt hp
    rw [len,if_neg (by rw [← BitVec.toNat_inj,w,bv_ofNat_toNat_of_lt (by omega),
      show (0#64).toNat = 0 from rfl]; omega)] at pos
    obtain ⟨u,vu,pu,rem,addr,ku⟩ := read_run (pc := 0x4850) readAt pos hn ((reg _ (by decide)).trans len)
      ((reg _ (by decide)).trans ptr) ((reg _ (by decide)).trans stride)
    have tu : Keep t u := ⟨reg.trans ku.1 (by decide) (by decide),fun q => (ku.2 q).trans (mem q)⟩
    rw [show cell v (recordAt l n) = cell s (recordAt l n) from (mem _).trans (same _),
      reg _ (by decide),key] at pu
    rw [scan]
    split
    next eq =>
      rw [if_pos eq] at pu
      exact ⟨_,_,_,by omega,by omega,st.trans vu,tu,pu,addr⟩
    next ne =>
      rw [if_neg ne] at pu
      obtain ⟨z,k,c,hk,cc,uz,kz,pz⟩ := ih pu (fun q => (tu.2 q).trans (same q)) (by omega)
        ((tu.1 _ (by decide)).trans key) rem ((tu.1 _ (by decide)).trans ptr)
        ((tu.1 _ (by decide)).trans stride)
      exact ⟨_,_,_,by omega,by omega,(st.trans vu).trans uz,
        ⟨tu.1.trans kz.1 (by decide) (by decide),fun q => (kz.2 q).trans (tu.2 q)⟩,pz⟩
def Result (s t : MachineState) (l : Fin 3) (tree : Nat) : Option Selected → Prop
  | none => t.pc = 0x4874
  | some win => t.pc = 0x4868 ∧ ∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt s l i tree win
theorem index_lt (s : MachineState) (addr : Nat → Nat) (key : Word) (n i : Nat)
    (h : scan s addr key n = some i) : i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ih h)
theorem lookup_run (hls : CodeAt im 0x47f0 loadLShift) (hh : CodeAt im 0x481c loadHdr)
    (hst : CodeAt im 0x484c stageCode) (hp : s.pc = 0x484c)
    (tag : s.getMem 0x1a040 = w l.val) (dg : Mid.DigMem s gd) (a : PrefixAt s j cache) :
    ∃ t k c, k ≤ 181 ∧ c ≤ 259 ∧ Steps im s k c t ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ q, t.getMem q = s.getMem q) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
      Result s t l (htTree l gd.pos.nat) (cache.wins.lookup (l.val,htTree l gd.pos.nat)) := by
  have hc0 : CodeAt im 0x484c [0xfd1ffe6f#32] := CodeAt.sub hst 0 1 (by decide)
  have hpr : CodeAt im 0x4850 probe := CodeAt.sub hst 1 6 (by decide)
  have fj : fetch im s = some (.base (.JAL .x28 0x1fffd0#21)) :=
    (CodeAt.fetch_at hc0 0 0xfd1ffe6f#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  let u0 := (s.setReg .x28 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1fffd0#21)
  have s0 : Steps im s 1 1 u0 := Steps.step fj (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, u0]) (Steps.refl _)
  have p0 : u0.pc = 0x481c := by change s.pc + signExtend21 0x1fffd0#21 = _; rw [hp]; rfl
  have t3_0 : u0.getReg .x28 &&& ~~~1#64 = 0x4850 := by
    have : u0.getReg .x28 = s.pc + 4#64 := by simp [u0, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [this, hp]; rfl
  have tag0 : u0.getMem 0x1a040 = w l.val := tag
  have dg0 : Mid.DigMem u0 gd := ⟨dg.pos, dg.leaf, dg.own0, dg.uLog, dg.leaves, dg.owners, dg.words⟩
  obtain ⟨v,sv,pv,sp,m,_,_,stride,key,lf,len,ptr⟩ := loadHdr_run hls hh p0 tag0 dg0
  rw [t3_0] at pv
  have cap : j ≤ 26 := a.count.trans (by decide)
  have wl := a.win l l.isLt
  have hn : (cell s (0x18040+8*l)).toNat ≤ 26 := by
    rw [wl.2.1,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have ms : ∀ a, v.getMem a = s.getMem a := m
  obtain ⟨t,k,c,hk,cc,vt,keep,out⟩ := scan_run hpr pv ms hn key
    (by rw [len,w,BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl) ptr stride
  refine ⟨_,_,_,by omega,by omega,(s0.trans sv).trans vt,
    (keep.1 _ (by decide)).trans (sp.trans (by simp [u0, MachineState.getReg, MachineState.setReg, MachineState.setPC])),
    fun q => (keep.2 q).trans (m q),(keep.1 _ (by decide)).trans key,(keep.1 _ (by decide)).trans lf,?_⟩
  have ht := lt_of_le_of_lt (Nat.div_le_self gd.pos.nat (2^(htBitOffset l+htHeight l))) (Short.pos_lt gd.pos)
  have f := a.lookup (tree := htTree l gd.pos.nat) l.isLt ht
  cases hidx : scan s (recordAt l) (w (htTree l gd.pos.nat)) (cell s (0x18040+8*l)).toNat with
  | none =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val,htTree l gd.pos.nat) <;> rw [e] at f
    · exact out
    · contradiction
  | some i =>
    rw [hidx] at f out
    cases e : cache.wins.lookup (l.val,htTree l gd.pos.nat) <;> rw [e] at f
    · contradiction
    · exact ⟨out.1,i,lt_of_lt_of_le (index_lt _ _ _ _ _ hidx) hn,out.2,f⟩
open Fold91
open TreeT (leafSrc leafDst)
abbrev layer (l : Fin 3) : Fin 4 := ⟨l.val,by omega⟩
def helperSub0 : List (BitVec 32) :=
  [0x0001ae37#32, 0x040e3e03#32, 0x00ce1393#32, 0x00003437#32, 0x94840413#32,
   0x00ff4bb7#32, 0x2a0b8b93#32, 0x1f800313#32, 0x00028fb7#32, 0x320e0663#32]
def helperSub2 : List (BitVec 32) :=
  [0x00034fb7#32, 0x1b0f8f93#32, 0x00200293#32, 0x305e0e63#32]
def helperSub1 : List (BitVec 32) :=
  [0x00c40413#32, 0x9f0b8b93#32, 0x0002ffb7#32, 0x930f8f93#32, 0x21000313#32, 0x3040006f#32]
def helperSub : List (BitVec 32) := helperSub0 ++ helperSub2 ++ helperSub1
theorem helperSub_length : helperSub.length = 20 := rfl
def initSuffix : List (BitVec 32) :=
  [0x02698ab3,0x00050337,0x006a8ab3,0x04800313,0x026984b3,0x000d4337,0x006484b3,
   0x01099c13,0x0183ec33]
/-- Yukon R3B (ours): the shared buffer init (`Fold91.Trace.SharedInit`, its tree-word stores a loop). -/
def init : List (BitVec 32) := Fold91.Trace.SharedInit.code
def helperTail : List (BitVec 32) := initSuffix ++ init ++ [0x00008067#32]
theorem helperTail_length : helperTail.length = 29 := rfl
shrincs_block hSub0 := symRun {} helperSub0 0x4a74#64 10
shrincs_block hSub2 := symRun {} helperSub2 0x4a9c#64 4
shrincs_block hSub1 := symRun {} helperSub1 0x4aac#64 6
shrincs_block initEnd := symRun {} initSuffix 0x4dc4#64 9
variable {lf : Nat} {co : List Nat}
structure Params (l : Fin 3) (lf : Nat) (s : MachineState) : Prop where
  entry : s.getReg .x8 = Link.savedEntry (layer l)
  out : s.getReg .x9 = w (leafDst lf)
  src : s.getReg .x21 = w (leafSrc (layer l) lf)
  tab : s.getReg .x23 = w (tabBase (layer l))
  hdr : s.getReg .x24 = (w l <<< 12) ||| (w lf <<< 16)
  cursor : s.getReg .x31 = w (SFit.activeBase l)
theorem params_loop (hsub : CodeAt im 0x4a74 helperSub) (htail : CodeAt im 0x4dc4 helperTail)
    (hp : s.pc = 0x4a74) (tag : s.getMem 0x1a040 = w l.val) (leaf : s.getReg .x19 = w lf) :
    ∃ t k, k ≤ 29 ∧ Steps im s k (k+6) t ∧ t.pc = 0x4de8 ∧ t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      (∀ a, t.getMem a = s.getMem a) ∧ Params l lf t := by
  have dst : s.getReg .x19 * 72#64 + 0xd4000#64 = w (leafDst lf) := by
    change s.getReg .x19 * w 72 + w 0xd4000 = _
    rw [leaf,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1; unfold leafDst; omega
  have src : s.getReg .x19 * w (24*htL l) + w 0x50000 = w (leafSrc (layer l) lf) := by
    rw [leaf,w,w,w,w,bv_ofNat_mul,bv_ofNat_add]
    congr 1; unfold leafSrc CosetNTT.chains layer; dsimp; ring
  have hs0 : CodeAt im 0x4a74 helperSub0 := CodeAt.sub hsub 0 10 (by decide)
  have hs2 : CodeAt im 0x4a9c helperSub2 := CodeAt.sub hsub 10 4 (by decide)
  have hs1 : CodeAt im 0x4aac helperSub1 := CodeAt.sub hsub 14 6 (by decide)
  have last : CodeAt im 0x4dc4 initSuffix := CodeAt.sub htail 0 9 (by decide)
  have tag' : s.getMem 0x1a040#64 = w l.val := tag
  have st0 := symRun_sound hSub0 hs0 s hp (by simp only [Result.obligs,hSub0.res,Oblig.all])
  set v0 := hSub0.res.toState s with hv0
  have r0 : RegsPreserved [.x6,.x7,.x8,.x23,.x28,.x31] s v0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, v0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have v0_28 : v0.getReg .x28 = w l.val := by
    simp only [hv0, Result.toState_getReg, hSub0.res, RegFile.get, E.eval, tag']
  have v0_7 : v0.getReg .x7 = w l.val <<< 12 := by
    simp only [hv0, Result.toState_getReg, hSub0.res, RegFile.get, E.eval, BinOp.eval, tag']; rfl
  have v0_6 : v0.getReg .x6 = 0x1f8#64 := rfl
  have v0_8 : v0.getReg .x8 = 0x2948#64 := rfl
  have v0_23 : v0.getReg .x23 = 0xff42a0#64 := rfl
  have v0_31 : v0.getReg .x31 = 0x28000#64 := rfl
  have v0_19 : v0.getReg .x19 = s.getReg .x19 := r0 .x19 (by decide)
  fin_cases l
  · have pv0 : v0.pc = 0x4dc4 := by
      simp only [hv0, Result.toState_pc, hSub0.res, E.eval, CmpOp.eval, tag']; decide
    have post := symRun_sound initEnd last v0 pv0 trivial
    set u := initEnd.res.toState v0
    have ru : RegsPreserved [.x6,.x9,.x21,.x24] v0 u := SymState.regsPreserved rfl v0 _
    refine ⟨u, 19, by decide, st0.trans post, rfl,
      (ru .x1 (by decide)).trans (r0 .x1 (by decide)),
      (ru .x2 (by decide)).trans (r0 .x2 (by decide)),
      (ru .x18 (by decide)).trans (r0 .x18 (by decide)),
      (ru .x19 (by decide)).trans v0_19,
      (ru .x20 (by decide)).trans (r0 .x20 (by decide)),
      fun a => (SymState.memEq_of_nil rfl v0 _ a).trans (m0 a),
      (ru .x8 (by decide)).trans v0_8, ?_, ?_,
      (ru .x23 (by decide)).trans v0_23, ?_, (ru .x31 (by decide)).trans v0_31⟩
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v0_19]; exact dst
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v0_19, v0_6]; exact src
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v0_19, v0_7, leaf]; rfl
  · have pv0 : v0.pc = 0x4a9c := by
      simp only [hv0, Result.toState_pc, hSub0.res, E.eval, CmpOp.eval, tag']; decide
    have st2 := symRun_sound hSub2 hs2 v0 pv0 trivial
    set v2 := hSub2.res.toState v0 with hv2
    have r2 : RegsPreserved [.x5,.x31] v0 v2 := SymState.regsPreserved rfl v0 _
    have m2 : ∀ a, v2.getMem a = v0.getMem a := SymState.memEq_of_nil rfl v0 _
    have pv2 : v2.pc = 0x4aac := by
      simp only [hv2, Result.toState_pc, hSub2.res, E.eval, CmpOp.eval, v0_28]; decide
    have st1 := symRun_sound hSub1 hs1 v2 pv2 trivial
    set v1 := hSub1.res.toState v2 with hv1
    have r1 : RegsPreserved [.x6,.x8,.x23,.x31] v2 v1 := SymState.regsPreserved rfl v2 _
    have m1 : ∀ a, v1.getMem a = v2.getMem a := SymState.memEq_of_nil rfl v2 _
    have pv1 : v1.pc = 0x4dc4 := rfl
    have post := symRun_sound initEnd last v1 pv1 trivial
    set u := initEnd.res.toState v1
    have ru : RegsPreserved [.x6,.x9,.x21,.x24] v1 u := SymState.regsPreserved rfl v1 _
    have v1_6 : v1.getReg .x6 = 0x210#64 := rfl
    have v1_7 : v1.getReg .x7 = w 1 <<< 12 := (r1 .x7 (by decide)).trans ((r2 .x7 (by decide)).trans v0_7)
    have v1_8 : v1.getReg .x8 = 0x2954#64 := by
      simp only [hv1, Result.toState_getReg, hSub1.res, RegFile.get, E.eval, BinOp.eval, r2 .x8 (by decide), v0_8]; rfl
    have v1_19 : v1.getReg .x19 = s.getReg .x19 := (r1 .x19 (by decide)).trans ((r2 .x19 (by decide)).trans v0_19)
    have v1_23 : v1.getReg .x23 = 0xff3c90#64 := by
      simp only [hv1, Result.toState_getReg, hSub1.res, RegFile.get, E.eval, BinOp.eval, r2 .x23 (by decide), v0_23]; rfl
    have v1_31 : v1.getReg .x31 = 0x2e930#64 := rfl
    refine ⟨u, 29, by decide, ((st0.trans st2).trans st1).trans post, rfl,
      (ru .x1 (by decide)).trans ((r1 .x1 (by decide)).trans ((r2 .x1 (by decide)).trans (r0 .x1 (by decide)))),
      (ru .x2 (by decide)).trans ((r1 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans (r0 .x2 (by decide)))),
      (ru .x18 (by decide)).trans ((r1 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans (r0 .x18 (by decide)))),
      (ru .x19 (by decide)).trans v1_19,
      (ru .x20 (by decide)).trans ((r1 .x20 (by decide)).trans ((r2 .x20 (by decide)).trans (r0 .x20 (by decide)))),
      fun a => (SymState.memEq_of_nil rfl v1 _ a).trans ((m1 a).trans ((m2 a).trans (m0 a))),
      (ru .x8 (by decide)).trans v1_8, ?_, ?_,
      (ru .x23 (by decide)).trans v1_23, ?_, (ru .x31 (by decide)).trans v1_31⟩
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v1_19]; exact dst
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v1_19, v1_6]; exact src
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v1_19, v1_7, leaf]; rfl
  · have pv0 : v0.pc = 0x4a9c := by
      simp only [hv0, Result.toState_pc, hSub0.res, E.eval, CmpOp.eval, tag']; decide
    have st2 := symRun_sound hSub2 hs2 v0 pv0 trivial
    set v2 := hSub2.res.toState v0 with hv2
    have r2 : RegsPreserved [.x5,.x31] v0 v2 := SymState.regsPreserved rfl v0 _
    have m2 : ∀ a, v2.getMem a = v0.getMem a := SymState.memEq_of_nil rfl v0 _
    have pv2 : v2.pc = 0x4dc4 := by
      simp only [hv2, Result.toState_pc, hSub2.res, E.eval, CmpOp.eval, v0_28]; decide
    have post := symRun_sound initEnd last v2 pv2 trivial
    set u := initEnd.res.toState v2
    have ru : RegsPreserved [.x6,.x9,.x21,.x24] v2 u := SymState.regsPreserved rfl v2 _
    have v2_6 : v2.getReg .x6 = 0x1f8#64 := (r2 .x6 (by decide)).trans v0_6
    have v2_7 : v2.getReg .x7 = w 2 <<< 12 := (r2 .x7 (by decide)).trans v0_7
    have v2_8 : v2.getReg .x8 = 0x2948#64 := (r2 .x8 (by decide)).trans v0_8
    have v2_19 : v2.getReg .x19 = s.getReg .x19 := (r2 .x19 (by decide)).trans v0_19
    have v2_23 : v2.getReg .x23 = 0xff42a0#64 := (r2 .x23 (by decide)).trans v0_23
    have v2_31 : v2.getReg .x31 = 0x341b0#64 := rfl
    refine ⟨u, 23, by decide, (st0.trans st2).trans post, rfl,
      (ru .x1 (by decide)).trans ((r2 .x1 (by decide)).trans (r0 .x1 (by decide))),
      (ru .x2 (by decide)).trans ((r2 .x2 (by decide)).trans (r0 .x2 (by decide))),
      (ru .x18 (by decide)).trans ((r2 .x18 (by decide)).trans (r0 .x18 (by decide))),
      (ru .x19 (by decide)).trans v2_19,
      (ru .x20 (by decide)).trans ((r2 .x20 (by decide)).trans (r0 .x20 (by decide))),
      fun a => (SymState.memEq_of_nil rfl v2 _ a).trans ((m2 a).trans (m0 a)),
      (ru .x8 (by decide)).trans v2_8, ?_, ?_,
      (ru .x23 (by decide)).trans v2_23, ?_, (ru .x31 (by decide)).trans v2_31⟩
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v2_19]; exact dst
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v2_19, v2_6]; exact src
    · simp only [u, Result.toState_getReg, initEnd.res, RegFile.get, E.eval, BinOp.eval, v2_19, v2_7, leaf]; rfl
def Input (l : Fin 3) (lf : Nat) (co : List Nat) (s : MachineState) :=
  ∀ c < htL l, NodeAt s (w (leafSrc (layer l) lf + 24*c)) (startOf l co lf c)
theorem init_loop (hc : CodeAt im pc init) (hp : s.pc = pc)
    (tr : s.getReg .x18 = w tree) (a : Params l lf s)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t, Steps im s 46 46 t ∧ t.pc = pc+76 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  obtain ⟨t,step,pt,o⟩ := Trace.SharedInit.run hc hp
  have m := o.frame
  have k (r : Reg) (h : r ∉ [.x5,.x6,.x11,.x12,.x22,.x25,.x26,.x27]) : t.getReg r = s.getReg r := o.regs r h
  refine ⟨t,step,pt,k _ (by decide),k _ (by decide),k _ (by decide),k _ (by decide),k _ (by decide),m,
    (k _ (by decide)).trans a.entry,
    ⟨?_,?_,fun i hi => o.zeros i hi,fun i hi => by omega,o.x5,(k _ (by decide)).trans a.out,o.x11,o.x12,
      (k _ (by decide)).trans a.src,o.x22,(k _ (by decide)).trans a.tab,(k _ (by decide)).trans a.hdr,
      o.x25,o.x26,o.x27⟩,?_⟩
  · intro i hi
    have size : (row91 (layer l)).size = htL l := by fin_cases l <;> rfl
    rw [size] at hi
    have len : htL l ≤ 22 := by fin_cases l <;> decide
    have space := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
    have lo : 0x3c000 ≤ leafSrc (layer l) lf := space.srcLo
    have up : leafSrc (layer l) lf + 528 ≤ 0xd4000 := space.srcHi
    refine node_keep (by omega) (start i hi) ?_
    intro z zlo zhi
    apply m
    simp [chRng]; omega
  · refine o.buffers tr ro (by fin_cases l <;> decide) ?_ (fun _ => rfl)
    intro i pad
    fin_cases l <;> first | change i < 6 ∧ 12 ≤ 2*i+1 at pad; omega
                          | change i < 7 ∧ 13 ≤ 2*i+1 at pad; omega
  · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor,Trace.first,low,Bool.false_eq_true,if_false,Trace.wide,
      Nat.mul_zero,Nat.add_zero]
    exact (k _ (by decide)).trans a.cursor
theorem shared_run {callWord : BitVec 32} {off : BitVec 21}
    (hsub : CodeAt im 0x4a74 helperSub) (htail : CodeAt im 0x4dc4 helperTail)
    (hc : CodeAt im pc [callWord]) (dec : decodeInstruction callWord = some (.base (.JAL .x1 off)))
    (target : pc + signExtend21 off = 0x4a74) (al : (pc + 4) &&& ~~~1#64 = pc + 4)
    (hp : s.pc = pc) (tag : s.getMem 0x1a040 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 77 ∧ Steps im s k (k+6) t ∧ t.pc = pc+4 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have jump := Steps.of_jal_ra ((CodeAt.fetch_at hc 0 callWord rfl s
    (hp.trans (BitVec.add_zero _).symm)).trans dec)
  rw [hp,target] at jump
  let a := (s.setReg .x1 (pc+4)).setPC 0x4a74
  change Steps im s 1 1 a at jump
  obtain ⟨v,k,hk,sv,pv,ra,sp,tv,iv,kv,m,args⟩ := params_loop hsub htail (s := a) (l := l) rfl tag
    (show a.getReg .x19 = w lf from leaf)
  have data : Input l lf co v := by
    intro i hi
    simp only [NodeAt,m]
    exact start i hi
  have ini : CodeAt im 0x4de8 init := CodeAt.sub htail 9 19 (by decide)
  have ret : CodeAt im 0x4e34 [0x00008067#32] := CodeAt.sub htail 28 1 (by decide)
  obtain ⟨u,vu,pu,ru,su,tu,iu,ku,fr,entry,g,cur⟩ :=
    init_loop ini pv (tv.trans (show a.getReg .x18 = w tree from tr)) args hl data
      (table_keep_high ro (fun q _ => m q))
  have back : u.getReg .x1 &&& ~~~1#64 = pc+4 := by
    rw [ru,ra]; exact al
  have ut := Steps.of_ret ret 0 rfl u pu
  rw [back] at ut
  refine ⟨_,1+k+46+1,by omega,(((jump.trans sv).trans vu).trans ut).of_eq rfl (by omega),rfl,
    su.trans sp,tu.trans tv,iu.trans iv,ku.trans kv,fun q hq => (fr q hq).trans (m q),
    entry,Trace.Compact.leave_gen _ g,?_⟩
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
  exact cur
theorem enter (hsub : CodeAt im 0x4a74 helperSub) (htail : CodeAt im 0x4dc4 helperTail)
    (hc : CodeAt im 0x4868 activeCode) (hp : s.pc = 0x4868) (tag : s.getMem 0x1a040 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 78 ∧ Steps im s k (k+6) t ∧ t.pc = Link.savedEntry (layer l) ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      t.getReg .x1 &&& ~~~1#64 = 0x4870 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  obtain ⟨pa,call⟩ := split_code hc
  change CodeAt im 0x486c [0x000400e7#32] at call
  obtain ⟨u,k,hk,run,pu,su,_,_,ku,fr,entry,g,cur⟩ :=
    shared_run (off := 0x20c#21) hsub htail pa rfl rfl rfl hp tag tr leaf hl start ro
  have fetch := (CodeAt.fetch_at call 0 0x000400e7 rfl u (by simpa using pu)).trans
    (show decodeInstruction 0x000400e7 = some (.base (.JALR .x1 .x8 0)) from rfl)
  let t := (u.setReg .x1 (u.pc+4)).setPC (Link.savedEntry (layer l))
  have step : ordinaryStep u (.base (.JALR .x1 .x8 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,entry,t]
    fin_cases l <;> rfl
  have ut : Steps im u 1 1 t := Steps.step fetch step (Steps.refl _)
  refine ⟨t,k+1,by omega,(run.trans ut).of_eq rfl (by omega),rfl,entry,?_,su,ku,fr,
    ⟨g.inputs,?_,g.zeros,g.outs,g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,
      g.x23,g.x24,g.x25,g.x26,g.x27⟩,?_⟩
  · change (u.pc+4) &&& ~~~1#64 = _; rw [pu]; rfl
  · refine Buffers.init (table_keep_high g.bufs.ro fun _ _ => rfl) g.bufs.treeWord g.zeros
      (fun i hi => (g.bufs.pairs i hi).treeWord) ?_
    intro i hi pad
    have low := (g.bufs.pairs i hi).snd (.inl pad)
    rw [S54F.Row.pair,if_pos pad] at low
    exact ⟨low.1,low.2⟩
  · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
    exact cur
def savedCost (l : Fin 3) (lf : Nat) :=
  Trace.Compact.price (layer l) (Trace.first (layer l) lf) (row91 (layer l)).size
theorem active_run (hsub : CodeAt im 0x4a74 helperSub) (htail : CodeAt im 0x4dc4 helperTail)
    (sites : Link.SavedAt im) (hc : CodeAt im 0x4868 activeCode) (hp : s.pc = 0x4868)
    (tag : s.getMem 0x1a040 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    SimRun im s (PairedVerify.NewRow.htLeafM l tree lf co true) (78+((savedCost l lf).steps+1)) fun t y c =>
      t.pc = 0x4870 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x20 = s.getReg .x20 ∧
      MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t ∧
      Trace.Recorded (layer l) lf y.2 t ∧ y.1.length = 3 ∧
      (∀ i < 3, NodeAt t (w (leafDst lf+24*i)) (y.1.getD i 0)) ∧
      c.cycles ≤ 85+(savedCost l lf).cycles ∧ c.calls = (savedCost l lf).calls ∧
      c.blocks = (savedCost l lf).blocks := by
  obtain ⟨v,k,hk,sv,pv,mode,ra,sp,idx,fr,g,cur⟩ := enter hsub htail hc hp tag tr leaf hl start ro
  have run := Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) (TreeT.leafSpace (l := layer l) ⟨lf,hl⟩) hl
    (Trace.Compact.signSites sites.bank) rfl (sites.fold _) (sites.ret _) pv mode g cur
  refine (SimRun.steps_then sv run).conseq (Nat.add_le_add_right hk _) ?_
  rintro t y c ⟨_,⟨pt,len,out,_,move,recAt,rfl⟩,_,rfl⟩ _
  refine ⟨pt.trans ra,(move.regs _ (by decide)).trans sp,(move.regs _ (by decide)).trans idx,
    fun q hq => (move.mem q hq).trans (fr q ?_),recAt,len,out,?_,?_,?_⟩
  · exact fun r hr => hq r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  all_goals simp only [ExecCost.add,savedCost]; omega
theorem leaf_lt (p : HTPos) (l : Fin 3) : p.leafAt l < htN l := by
  fin_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt
variable {p : Parts} {sk : SecretKey} {msg : Message} {win : Selected}
theorem protect (h : MemEqOutside Starts.frame s t) : Protected s t := by
  intro i hi
  apply h
  simp only [Starts.frame,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,bv_ofNat_toNat_of_lt (by omega : i < 2^64)]
  omega
theorem digest_keep (d : Mid.DigMem s gd)
    (fr : ∀ q : Word, 0x10e0 ≤ q.toNat → q.toNat < 0x1578 → t.getMem q = s.getMem q) :
    Mid.DigMem t gd := by
  refine ⟨(fr _ (by decide) (by decide)).trans d.pos,fun l hl => (fr _ ?_ ?_).trans (d.leaf l hl),
    (fr _ (by decide) (by decide)).trans d.own0,(fr _ (by decide) (by decide)).trans d.uLog,
    fun l hl => (fr _ ?_ ?_).trans (d.leaves l hl),fun l hl => (fr _ ?_ ?_).trans (d.owners l hl),
    fun l => (fr _ ?_ ?_).trans (d.words l)⟩
  all_goals
    rw [BitVec.toNat_add,bv_ofNat_toNat_of_lt (by omega)]
    norm_num [ShrincsGolfCandidate.S2795.Machine.Img.ADDR_POS,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_LEAVES,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_OWNERS,
      ShrincsGolfCandidate.S2795.Machine.Img.ADDR_BGS_RK]
    omega
def Hit (s t : MachineState) (l : Fin 3) (tree lf : Nat) (win : Selected)
    (cache : PrefixCache) (y : Option (Selected × Active × PrefixCache)) (c : ExecCost) : Prop :=
  t.pc = 0x4870 ∧ SFit.treePost l true s t c.cycles ∧
  (∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt t l i tree win) ∧
  (∃ a, y = some (win,a,cache) ∧ Trace.Recorded (layer l) lf a t) ∧
  c.calls = TreeField.prfCalls (layer l) + (savedCost l lf).calls ∧ c.calls = c.blocks
theorem cost_bound (l : Fin 3) (lf : Nat) :
    Starts.steps (layer l) + (182+(78+((savedCost l lf).steps+1))) ≤ SFit.hit l ∧
    (savedCost l lf).calls = (savedCost l lf).blocks := by
  rw [savedCost,Trace.active_charge _ l.isLt]
  fin_cases l <;> decide +kernel
theorem frame_keep (hl : lf < htN l) (m : MemEqOutside Starts.frame s t)
    {u : MachineState} (fr : MemEqOutside (Trace.frame (layer l) (leafDst lf)) t u) :
    MemEqOutside (SFit.treeFrame l true) s u := by
  have sp := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
  have lo : 0xd4000 ≤ leafDst lf := sp.dstLo
  have up : leafDst lf+72 ≤ 0x100000 := sp.dstHi
  have ne : l.val ≠ 3 := by omega
  have low : Trace.isTop (layer l) = false := decide_eq_false ne
  intro q hq
  refine (fr q ?_).trans (m q ?_)
  all_goals
    simp [Trace.frame,Trace.slab,low,genRange,chRng,SFit.treeFrame,ne,Starts.frame,layer] at hq ⊢
    omega
theorem win_keep (hl : lf < htN l) {i : Nat} (hi : i < 26)
    (fr : MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t)
    (a : WinAt s l i tree win) : WinAt t l i tree win := by
  have space := TreeT.leafSpace (l := layer l) ⟨lf,hl⟩
  have up : leafDst lf + 72 ≤ 0x100000 := space.dstHi
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  have lim : SFit.activeBase (l.val+1) ≤ 0x3acf0 := (SFit.active_room l l.isLt).2.2
  have keep (d : Nat) (hd : 0xb80000 ≤ d ∧ d < 0xeda000) : cell t d = cell s d := by
    apply fr
    rw [show (w d).toNat = d from bv_ofNat_toNat_of_lt (by omega)]
    simp [Trace.frame,Trace.slab,low,genRange,chRng,layer]; omega
  have room (k : Nat) (hk : k ≤ 22) :
      cell t (recordAt l i+8*k) = cell s (recordAt l i+8*k) := by
    apply keep
    unfold recordAt base SFit.retry; omega
  refine ⟨a.bound,(room 0 (by decide)).trans a.key,?_,a.size,fun c hc =>
    ⟨(a.digit c hc).1,(room (1+c) ?_).trans (a.digit c hc).2⟩⟩
  · refine Release.pair (a := heap l i) (b := heap l i) (s := s) (by omega) ?_ a.pair
    intro k hk
    have max : Release.words l ≤ (if l.val = 1 then 8192 else 4096) := by fin_cases l <;> decide
    apply keep
    unfold heap base SFit.retry
    split_ifs at max ⊢ <;> omega
  · have max : htL (l.val+1) ≤ 22 := by fin_cases l <;> decide
    omega
structure At (im : Image) : Prop where
  lshift : CodeAt im 0x47f0 loadLShift
  hdr    : CodeAt im 0x481c loadHdr
  stage  : CodeAt im 0x484c stageCode
  hsub   : CodeAt im 0x4a74 helperSub
  htail  : CodeAt im 0x4dc4 helperTail
theorem cached_run (hc : At p.image) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (target : Starts.pc (layer l) 56 + signExtend21 d = 0x484c)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : PrefixAt s j cache)
    (hit : cache.wins.lookup (l.val,htTree l gd.pos.nat) = some win) (up : Node) :
    SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l up cache) (SFit.hit l)
      fun t y c => Hit s t l (htTree l gd.pos.nat) (gd.pos.leafAt l) win cache y c := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have link := p.link fit
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_,tree_lt⟩ tr
  let lf := gd.pos.leafAt l
  have hl := leaf_lt gd.pos l
  have cost := cost_bound l lf
  simp only [pairedTreeS,hit]
  refine SimRun.conseq (SimRun.bind_flat (m₂ := 182+(78+((savedCost l lf).steps+1)))
    (Q := fun t y c => Hit s t l (htTree l gd.pos.nat) lf win cache y c) lower ?_)
    cost.1 (fun _ _ _ a _ => a)
  rintro t co c ⟨pos,stack,fr,inputs,mat,cy,bl,ca,room⟩ _
  have jump := Sr.UO.Retry.jump (link.lowerExit l) d dec pos
  rw [target] at jump
  have dig := digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
  have tag' : (t.setPC 0x484c).getMem 0x1a040 = w l.val := (fr _ (by simp [Starts.frame])).trans tag
  obtain ⟨v,k,z,hk,hz,tv,sp,m,key,leaf,res⟩ := lookup_run hc.lshift hc.hdr hc.stage
    (s := t.setPC 0x484c) rfl tag' (digest_keep dig (fun _ _ _ => rfl)) (same_bans (fun _ => rfl) (a.keep (protect fr)))
  rw [hit,Result] at res
  obtain ⟨pv,i,hi,idx,winAt⟩ := res
  have act : CodeAt p.image 0x4868 activeCode := CodeAt.sub hc.stage 7 2 (by decide)
  have same (q) : v.getMem q = t.getMem q := m q
  have start : Input l lf co v := by
    intro r hr
    simp only [NodeAt,same]
    exact mat lf hl r hr
  have ro := table_keep_high (loaded (p.data_at fit inputs.1).2.1 (layer l)) (t := v)
    (fun q _ => same q)
  have run := active_run hc.hsub hc.htail link.lower.folds act pv ((m _).trans tag') key leaf hl start ro
  have pre := jump.trans tv
  refine (simMapBind (SimRun.steps_then pre run) _).conseq ?_ ?_
  · dsimp only [lf]; omega
  rintro b y _ ⟨val,⟨k',⟨last,sb,ib,mem,recAt,_,_,charge,calls,blocks⟩,_,rfl⟩,rfl⟩ _
  have old : MemEqOutside Starts.frame s v := fun q hq => (same q).trans (fr q hq)
  have found : WinAt v l i (htTree l gd.pos.nat) win := by
    refine ⟨winAt.bound,(same _).trans winAt.key,?_,winAt.size,fun r hr =>
      ⟨(winAt.digit r hr).1,(same _).trans (winAt.digit r hr).2⟩⟩
    exact Release.pair (a := heap l i) (b := heap l i) (s := t.setPC 0x484c) (by omega)
      (fun _ _ => same _) winAt.pair
  refine ⟨last,⟨sb.trans (sp.trans stack),?_,
    frame_keep hl old mem⟩,⟨i,hi,ib.trans idx,win_keep hl hi mem found⟩,⟨_,rfl,recAt⟩,?_,?_⟩
  · have bound := room lf true
    change c.cycles + ((savedCost l lf).cycles + 1 + 600 + 0) ≤ SFit.hit l at bound
    dsimp only [lf] at bound
    simp only [ExecCost.add,if_true]
    omega
  · simp only [ExecCost.add,ca,calls,Nat.zero_add,lf]
  · dsimp only [lf] at cost
    simp only [ExecCost.add,ca,bl,calls,blocks,Nat.zero_add,cost.2]
theorem miss_run (hc : At p.image) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (target : Starts.pc (layer l) 56 + signExtend21 d = 0x484c)
    (hp : s.pc = Starts.pc (layer l) ∧ s.getReg .x2 = 0xfa0000) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (PairedVerify.NewRow.coefsM (skSeedOf sk) l (htTree l gd.pos.nat))
      (Starts.steps (layer l)+182) fun t cs c =>
        t.pc = 0x4874 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
        MemEqOutside Starts.frame s t ∧ Matrix (layer l) cs t ∧
        c.cycles ≤ Starts.cycles (layer l)+260 ∧ c.calls = TreeField.prfCalls (layer l) ∧
        c.blocks = c.calls := by
  have tree_lt : htTree l gd.pos.nat < 2^64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Short.pos_lt gd.pos)
  have lower := p.lower_run fit (l := layer l) l.isLt inp hp base ⟨_,tree_lt⟩ tr
  refine lower.then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,_,mat,cy,bl,ca,_⟩ _
  have jump := Sr.UO.Retry.jump ((p.link fit).lowerExit l) d dec pos
  rw [target] at jump
  have dig := digest_keep dg (t := t) (fun q lo hi => fr q (by simp [Starts.frame]; omega))
  have tag' : (t.setPC 0x484c).getMem 0x1a040 = w l.val := (fr _ (by simp [Starts.frame])).trans tag
  obtain ⟨v,k,z,hk,hz,tv,sp,m,key,leaf,res⟩ := lookup_run hc.lshift hc.hdr hc.stage
    (s := t.setPC 0x484c) rfl tag' (digest_keep dig (fun _ _ _ => rfl)) (same_bans (fun _ => rfl) (a.keep (protect fr)))
  rw [empty,Result] at res
  have same (q) : v.getMem q = t.getMem q := m q
  refine ⟨_,_,_,?_,jump.trans tv,res,sp.trans stack,key,leaf,
    fun q hq => (same q).trans (fr q hq),?_,?_,?_,?_⟩
  · omega
  · intro i hi r hr
    simp only [NodeAt,same]
    exact mat i hi r hr
  all_goals simp only [ExecCost.add]; omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Winner
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Resume
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S54 (seedOf lineG)
open Ntt.Pass (w)
open Starts (Parts)
open StrideRun
open Retry
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
variable {im : Image} {p : Parts} {pc : Word} {s t u : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {cache : PrefixCache} {gd : PairedVerify.Item}
def save : List (BitVec 32) := [0x0e0b3e03, 0x0001a1b7, 0x0081b023, 0x0091b423, 0x0121b823, 0x0131bc23, 0x0341b023, 0x0351b423, 0x03c1b823]
def skip : List (BitVec 32) := [0x1140006f]
def key0 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x00018eb7, 0x060e8f13, 0x200e8e93]
def go0 : List (BitVec 32) := [0x06c0006f]
def key1 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x009e5e13, 0x00018eb7, 0x058e8f13, 0x100e8e93]
def go1 : List (BitVec 32) := [0x0500006f]
def key2 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x013e5e13, 0x00010eb7, 0x040e8e93]
def go2 : List (BitVec 32) := [0x0140006f]
def key3 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x01ce5e13, 0x00010eb7]
def set : List (BitVec 32) := [0x006e5313, 0x00331313, 0x01d30333, 0x00033383, 0x00100f13, 0x01cf1f33, 0x01e3e3b3, 0x00733023]
def joinSet : List (BitVec 32) := [0x01c0006f]
def push : List (BitVec 32) := [0x000f3f83, 0x003f9313, 0x01d30333, 0x01c33023, 0x001f8f93, 0x01ff3023]
def restore : List (BitVec 32) := [0x0001a1b7, 0x0001b403, 0x0081b483, 0x0101b903, 0x0181b983, 0x0201ba03, 0x0281ba83, 0x00001b37, 0x00fa0137, 0xb69ff0ef]
def reject : List (BitVec 32) := [0x001a8a93, 0xff1a8313, 0xc00312e3]
def endFail : List (BitVec 32) := [0xc19ff06f]
def prepHoleR : List (BitVec 32) := [
  0x0078d893#32, 0x03961293#32, 0x0058e8b3#32, 0x00765613#32, 0x011fb423#32, 0x00cfb823#32,
  0x0ffff293#32, 0x00040337#32, 0x006282b3#32, 0x00a2b023#32, 0x00e2b423#32, 0x01ee8eb3#32,
  0x020f8f93#32, 0x0ffff293#32, 0x9a0290e3#32, 0xda4fe06f#32]
def code := save ++ skip ++ key0 ++ go0 ++ key1 ++ go1 ++ key2 ++ go2 ++ key3 ++
  set ++ joinSet ++ push ++ restore ++ reject ++ endFail ++ prepHoleR
structure At (im : Image) (pc : Word) : Prop where
  saveAt : CodeAt im (pc+824) save
  skipAt : CodeAt im (pc+860) skip
  key0At : CodeAt im (pc+864) key0
  go0At : CodeAt im (pc+884) go0
  key1At : CodeAt im (pc+888) key1
  go1At : CodeAt im (pc+912) go1
  key2At : CodeAt im (pc+916) key2
  go2At : CodeAt im (pc+936) go2
  key3At : CodeAt im (pc+940) key3
  setAt : CodeAt im (pc+956) set
  joinSetAt : CodeAt im (pc+988) joinSet
  pushAt : CodeAt im (pc+992) push
  restoreAt : CodeAt im (pc+1016) restore
  rejectAt : CodeAt im (pc+1056) reject
  endFailAt : CodeAt im (pc+1068) endFail
theorem placed (a : CodeAt im (pc+824) code) : At im pc := by
  constructor
  · have h := CodeAt.sub a 0 9 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 9 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 10 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 15 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 16 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 22 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 23 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 28 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 29 4 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 33 8 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 41 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 42 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 48 10 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 58 3 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 61 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
shrincs_block saveBlock := symRun {} save 0x1000#64 9
shrincs_block key0Block := symRun {} key0 0x1000#64 5
shrincs_block key1Block := symRun {} key1 0x1000#64 6
shrincs_block key2Block := symRun {} key2 0x1000#64 5
shrincs_block key3Block := symRun {} key3 0x1000#64 4
shrincs_block pushBlock := symRun {} push 0x1000#64 6
shrincs_block setBlock := symRun {} set 0x1000#64 8
shrincs_block restoreBlock := symRun { noAlias := true } restore 0x4724#64 10
shrincs_block rejectBlock := symRun {} reject 0x1000#64 3
structure Spill (s : MachineState) (x : BitVec 256) (fuel i j : Nat) (pos : HTPos) : Prop where
  salt : value (cell s 0x1a000) (cell s 0x1a008) = (lineG (seedOf x) i).val
  step : value (cell s 0x1a010) (cell s 0x1a018) = (seedOf x).2.val.val
  remaining : cell s 0x1a020 = w fuel
  rejected : cell s 0x1a028 = w j
  key : cell s 0x1a030 = w pos.nat
variable {pos : HTPos}
theorem save_run (hc : At im pc) (hp : s.pc = pc+824)
    (a : Live p s sk msg top x fuel i j cache) (d : Mid.DigMem s gd) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = pc+1136 ∧ Spill t x fuel i j gd.pos ∧
      MemEqOutside [(0x1a000,0x1a038)] s t ∧ t.getReg .x2 = s.getReg .x2 := by
  let v := saveBlock.res.st.toState s (saveBlock.res.pc.eval s + (pc+824-0x1000#64))
  have run : Steps im s 9 9 v := symRun_reloc saveBlock rfl hc.saveAt s hp (by
    simp only [Result.obligs,saveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.base]
    decide)
  have last : v.pc = pc+860 := bv_reloc_off pc 824 4132 860 rfl
  have jump := Sr.UO.Retry.jump hc.skipAt 276 rfl last
  have key : s.getMem (s.getReg .x22 + 224#64) = w gd.pos.nat := by rw [a.base]; exact d.pos
  refine ⟨_,run.trans jump,BitVec.add_assoc pc 860 276,⟨a.salt.1,a.salt.2,a.remaining,a.rejected,key⟩,?_,rfl⟩
  change MemEqOutside _ s v
  exact SymState.memEqOutside _ _ fun kv hkv q hq => by
    have out := hq _ (List.mem_singleton.2 rfl)
    simp only [saveBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp [Addr.eval] at out
theorem bit_run (hc : At im pc) (hp : s.pc = pc+956) {k a : Nat} (hk : k < 2^18)
    (ha : a = 0x10000 ∨ a = 0x10040) (key : s.getReg .x28 = w k) (addr : s.getReg .x29 = w a) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+1016 ∧
      cell t (a+8*(k/64)) = cell s (a+8*(k/64)) ||| (1#64 <<< (k%64)) ∧
      ∀ q : Word, q ≠ w (a+8*(k/64)) → t.getMem q = s.getMem q := by
  have eq : ((s.getReg .x28 >>> 6) <<< 3) + s.getReg .x29 = w (a+8*(k/64)) := by
    rw [key,addr]; exact Gate.bitA k a (by omega)
  have count : (s.getReg .x28).toNat % 64 = k%64 := by rw [key,w,bv_ofNat_toNat_of_lt (by omega)]
  let v := setBlock.res.st.toState s (setBlock.res.pc.eval s + (pc+956-0x1000#64))
  have run : Steps im s 8 8 v := symRun_reloc setBlock rfl hc.setAt s hp (by
    simp only [Result.obligs,setBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
  have last : v.pc = pc+988 := bv_reloc_off pc 956 4128 988 rfl
  have jump := Sr.UO.Retry.jump hc.joinSetAt 28 rfl last
  refine ⟨_,run.trans jump,BitVec.add_assoc pc 988 28,?_,?_⟩
  · change cell v (a+8*(k/64)) = _
    simp only [v,cell,SymState.toState_getMem,setBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,count]; simp only [w, ↓reduceIte]
  · intro q nq
    change v.getMem q = _
    simp only [v,SymState.toState_getMem,setBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq]
    rw [if_neg nq]
theorem push_run (hc : At im pc) (hp : s.pc = pc+992) {n a b : Nat} (hn : n < 26)
    (ha : a = 0x18100 ∨ a = 0x18200) (hb : b = 0x18058 ∨ b = 0x18060)
    (addr : s.getReg .x29 = w a) (len : s.getReg .x30 = w b) (cnt : cell s b = w n) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+1016 ∧ cell t b = w (n+1) ∧
      cell t (a+8*n) = s.getReg .x28 ∧
      ∀ q : Word, q ≠ w (a+8*n) → q ≠ w b → t.getMem q = s.getMem q := by
  have get : s.getMem (s.getReg .x30) = w n := by rw [len]; exact cnt
  have eq : (s.getMem (s.getReg .x30) <<< 3) + s.getReg .x29 = w (a+8*n) := by
    rw [get,addr,w,w,bv_shl_ofNat_eq _ _ (by decide) (by omega),bv_ofNat_add,w]
    congr 1; omega
  have ne : w b ≠ w (a+8*n) := by
    rw [Ne,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  let v := pushBlock.res.st.toState s (pushBlock.res.pc.eval s + (pc+992-0x1000#64))
  have run : Steps im s 6 6 v := symRun_reloc pushBlock rfl hc.pushAt s hp (by
    simp only [Result.obligs,pushBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    constructor <;> exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega))
  have last : v.pc = pc+1016 := bv_reloc_off pc 992 4120 1016 rfl
  refine ⟨v,run,last,?_,?_,?_⟩
  · change cell v b = _
    simp only [v,cell,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    rw [get,len,if_pos (show BitVec.ofNat 64 b = w b from rfl)]
    exact bv_ofNat_add n 1
  · change cell v (a+8*n) = _
    simp only [v,cell,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    rw [if_neg (Ne.symm ne),if_pos (show BitVec.ofNat 64 (a+8*n) = w (a+8*n) from rfl)]
  · intro q na nb
    change v.getMem q = _
    simp only [v,SymState.toState_getMem,pushBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    erw [eq,len]
    rw [if_neg nb,if_neg na]
theorem distinct {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (ne : a ≠ b) : w a ≠ w b := by
  rw [Ne,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt ha,bv_ofNat_toNat_of_lt hb]
  exact ne
theorem bit_set {a k : Nat} (ha : a ≤ 0x10040) (hk : k < 2^18)
    (write : cell t (a+8*(k/64)) = cell s (a+8*(k/64)) ||| (1#64 <<< (k%64)))
    (fr : ∀ q : Word, q ≠ w (a+8*(k/64)) → t.getMem q = s.getMem q) (l : Nat) (hl : l < 2^18) :
    bit t a l = (l == k || bit s a l) := by
  unfold bit
  by_cases same : l/64 = k/64
  · rw [same,write,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.or_comm]
    by_cases h : l = k
    · subst l; simp [Nat.mod_lt k (by decide : 0 < 64)]
    have e : l%64 < k%64 ∨ l%64-k%64 ≠ 0 := by omega
    rcases e with e|e <;> simp [e,h]
  · have ne := distinct (a := a+8*(l/64)) (b := a+8*(k/64)) (by omega) (by omega) (by omega)
    rw [show cell t (a+8*(l/64)) = cell s (a+8*(l/64)) from fr _ ne,
      beq_eq_false_iff_ne.mpr (by omega : l ≠ k),Bool.false_or]
theorem win_keep (hc : PrefixAt s j cache)
    (keep : ∀ a, 0x18040 ≤ a ∧ a < 0x18058 ∨ 0xb80000 ≤ a ∧ a < 0xeda000 → cell t a = cell s a) :
    ∀ l < 3, (wins l cache.wins).length ≤ j ∧
      cell t (0x18040 + 8*l) = BitVec.ofNat 64 (wins l cache.wins).length ∧
      WinList t l (wins l cache.wins) := by
  intro l hl
  obtain ⟨len,num,data⟩ := hc.win _ hl
  exact ⟨len,(keep _ (by left; omega)).trans num,
    WinList.keep_heap (fun a h => keep a (.inr h)) hl (len.trans hc.count) data⟩
theorem bad_keep {a : Nat} {xs : List Nat} (h : BadList s a xs)
    (keep : ∀ k < xs.length, cell t (a+8*k) = cell s (a+8*k)) : BadList t a xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at keep
    exact ⟨h.1,(keep _ (by omega)).trans h.2.1,ih h.2.2 (fun k hk => keep k (by omega))⟩
structure Pending (s : MachineState) (j : Nat) (cache : PrefixCache) : Prop where
  prefixAt : PrefixAt s (j+1) cache
  one : cache.bad1.length ≤ j
  zero : cache.bad0.length ≤ j
theorem Pending.start (h : PrefixAt s j cache) (cap : j ≤ REJ_CAP) : Pending s j cache :=
  ⟨⟨by omega,h.b3,h.b2,⟨by have := h.b1.1; omega,h.b1.2⟩,
    ⟨by have := h.b0.1; omega,h.b0.2⟩,fun l hl =>
      ⟨(h.win l hl).1.trans (by omega),(h.win l hl).2⟩⟩,h.b1.1,h.b0.1⟩
def Change (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 0x10000 ∨ 0x19000 ≤ q.toNat → t.getMem q = s.getMem q
theorem apply_bit (hc : At im pc) (hp : s.pc = pc+956) (h : PrefixAt s (j+1) cache)
    {l : Nat} (layer : l = 2 ∨ l = 3)
    (key : s.getReg .x28 = w (if l = 2 then 512*pos.lf3.val+pos.lf2.val else pos.lf3.val))
    (addr : s.getReg .x29 = w (if l = 2 then 0x10040 else 0x10000)) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+1016 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos l) := by
  have b : pos.lf2.val < 512 := pos.lf2.isLt
  have a : pos.lf3.val < 412 := pos.lf3.isLt
  let k := if l = 2 then 512*pos.lf3.val+pos.lf2.val else pos.lf3.val
  let base := if l = 2 then 0x10040 else 0x10000
  have hk : k < 2^18 := by unfold k; split <;> omega
  have hb : base = 0x10000 ∨ base = 0x10040 := by unfold base; split <;> simp
  obtain ⟨t,run,last,write,fr⟩ := bit_run hc hp hk hb key addr
  have range : 0x10000 ≤ base+8*(k/64) ∧ base+8*(k/64) < 0x18040 := by
    unfold base k; split <;> omega
  have keep (d : Nat) (hd : 0x18040 ≤ d ∧ d < 0xeda000) : cell t d = cell s d :=
    fr _ (distinct (by omega) (by omega) (by omega))
  have cap : j+1 ≤ 26 := h.count.trans (by decide)
  have h1 := h.b1.1
  have h0 := h.b0.1
  have one := bad_keep (t := t) h.b1.2.2 (fun _ _ => keep _ (by omega))
  have zero := bad_keep (t := t) h.b0.2.2 (fun _ _ => keep _ (by omega))
  have win := win_keep (t := t) h (fun _ _ => keep _ (by omega))
  have bits := bit_set (by omega) hk write fr
  refine ⟨_,run,last,fun q hq => fr q ?_,?_⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  rcases layer with rfl|rfl <;>
    refine ⟨h.count,?_,?_,⟨h1,(keep _ (by decide)).trans h.b1.2.1,one⟩,
      ⟨h0,(keep _ (by decide)).trans h.b0.2.1,zero⟩,win⟩
  · intro z hz
    refine Eq.trans (congrArg (fun v : Word => v.getLsbD (z%64)) (fr _ (distinct (a := 0x10000+8*(z/64)) (by omega) (by omega) ?_))) (h.b3 z hz)
    change 0x10000+8*(z/64) ≠ 0x10040+8*((512*pos.lf3.val+pos.lf2.val)/64)
    omega
  · intro z hz
    refine (bits z hz).trans ?_
    change (_ || bit s 0x10040 z) =
      ((pos.lf3.val,pos.lf2.val)::cache.bad2).contains (z/512,z%512)
    rw [h.b2 z hz,List.contains_cons]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,Prod.mk.injEq]
    change z = 512*pos.lf3.val+pos.lf2.val ↔ _
    omega
  · intro z hz
    refine (bits z (by omega)).trans ?_
    change (_ || bit s 0x10000 z) = (pos.lf3.val::cache.bad3).contains z
    rw [h.b3 z hz,List.contains_cons]
    rfl
  · intro z hz
    refine Eq.trans (congrArg (fun v : Word => v.getLsbD (z%64)) (fr _ (distinct (a := 0x10040+8*(z/64)) (by omega) (by omega) ?_))) (h.b2 z hz)
    change 0x10040+8*(z/64) ≠ 0x10000+8*(pos.lf3.val/64)
    omega
theorem push0 (hc : At im pc) (hp : s.pc = pc+992) (h : Pending s j cache)
    (key : s.getReg .x28 = w (pos.nat))
    (addr : s.getReg .x29 = w (0x18200))
    (len : s.getReg .x30 = w (0x18060)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+1016 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos 0) := by
  have cap : j+1 ≤ 26 := h.prefixAt.count.trans (by decide)
  have h0 := h.zero
  have h1 := h.one
  have bound := Short.pos_lt pos
  obtain ⟨t,run,last,num,write,fr⟩ := push_run (n := cache.bad0.length)
    (a := 0x18200) (b := 0x18060) hc hp (by omega) (by decide) (by decide) addr len h.prefixAt.b0.2.1
  have keep (d : Nat) (lo : d < 2^64) (ne : d ≠ 0x18200+8*cache.bad0.length)
      (nz : d ≠ 0x18060) : cell t d = cell s d :=
    fr _ (distinct (b := 0x18200+8*cache.bad0.length) lo (by omega) ne) (distinct lo (by decide) nz)
  have one : BadList t 0x18100 cache.bad1 :=
    bad_keep h.prefixAt.b1.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have zero : BadList t 0x18200 cache.bad0 :=
    bad_keep h.prefixAt.b0.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have win := win_keep (t := t) h.prefixAt (fun d hd => keep d (by omega) (by omega) (by omega))
  refine ⟨_,run,last,fun q hq => fr q ?_ ?_,h.prefixAt.count,?_,?_,
    ⟨Nat.le_succ_of_le h1,(keep 0x18058 (by decide) (by omega) (by decide)).trans h.prefixAt.b1.2.1,one⟩,
    ⟨Nat.succ_le_succ h0,num,bound,write.trans key,zero⟩,win⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · rintro rfl; change 0x18060 < 0x10000 ∨ 0x19000 ≤ 0x18060 at hq; omega
  · intro z hz; rw [bit,keep (0x10000+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b3 _ hz
  · intro z hz; rw [bit,keep (0x10040+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b2 _ hz
theorem push1 (hc : At im pc) (hp : s.pc = pc+992) (h : Pending s j cache)
    (key : s.getReg .x28 = w (htTree 0 pos.nat))
    (addr : s.getReg .x29 = w (0x18100))
    (len : s.getReg .x30 = w (0x18058)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+1016 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos 1) := by
  have cap : j+1 ≤ 26 := h.prefixAt.count.trans (by decide)
  have h0 := h.zero
  have h1 := h.one
  have bound := Short.pos_lt pos
  obtain ⟨t,run,last,num,write,fr⟩ := push_run (n := cache.bad1.length)
    (a := 0x18100) (b := 0x18058) hc hp (by omega) (by decide) (by decide) addr len h.prefixAt.b1.2.1
  have keep (d : Nat) (lo : d < 2^64) (ne : d ≠ 0x18100+8*cache.bad1.length)
      (nz : d ≠ 0x18058) : cell t d = cell s d :=
    fr _ (distinct (b := 0x18100+8*cache.bad1.length) lo (by omega) ne) (distinct lo (by decide) nz)
  have one : BadList t 0x18100 cache.bad1 :=
    bad_keep h.prefixAt.b1.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have zero : BadList t 0x18200 cache.bad0 :=
    bad_keep h.prefixAt.b0.2.2 (fun k hk => keep _ (by omega) (by omega) (by omega))
  have win := win_keep (t := t) h.prefixAt (fun d hd => keep d (by omega) (by omega) (by omega))
  have ht : htTree 0 pos.nat < 2^64 := lt_of_le_of_lt (Nat.div_le_self pos.nat 512) bound
  refine ⟨_,run,last,fun q hq => fr q ?_ ?_,h.prefixAt.count,?_,?_,
    ⟨Nat.succ_le_succ h1,num,ht,write.trans key,one⟩,
    ⟨Nat.le_succ_of_le h0,(keep 0x18060 (by decide) (by omega) (by decide)).trans h.prefixAt.b0.2.1,zero⟩,win⟩
  · rintro rfl; rw [w,bv_ofNat_toNat_of_lt (by omega)] at hq; omega
  · rintro rfl; change 0x18058 < 0x10000 ∨ 0x19000 ≤ 0x18058 at hq; omega
  · intro z hz; rw [bit,keep (0x10000+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b3 _ hz
  · intro z hz; rw [bit,keep (0x10040+8*(z/64)) (by omega) (by omega) (by omega)]; exact h.prefixAt.b2 _ hz
def exitPC (pc : Word) (l : Nat) : Word :=
  pc + match l with | 0 => 864 | 1 => 888 | 2 => 916 | _ => 940
theorem mark_run (hc : At im pc) {l : Nat} (hl : l < 4) (hp : s.pc = exitPC pc l)
    (h : Pending s j cache) (key : cell s 0x1a030 = w pos.nat) :
    ∃ t k, k ≤ 15 ∧ Steps im s k k t ∧ t.pc = pc+1016 ∧ Change s t ∧
      PrefixAt t (j+1) (cache.mark pos l) := by
  have bound := Short.pos_lt pos
  have b0 : pos.lf0.val < 512 := pos.lf0.isLt
  have b1 : pos.lf1.val < 992 := pos.lf1.isLt
  have b2 : pos.lf2.val < 512 := pos.lf2.isLt
  have q2 : pos.nat / 2^19 = 512*pos.lf3.val + pos.lf2.val := by unfold HTPos.nat; omega
  have q3 : pos.nat / 2^28 = pos.lf3.val := by unfold HTPos.nat; omega
  interval_cases l
  · let v := key0Block.res.st.toState s (key0Block.res.pc.eval s + (pc+864-0x1000#64))
    have step : Steps im s 5 5 v := symRun_reloc key0Block rfl hc.key0At s hp (by
      simp only [Result.obligs,key0Block.res,Oblig.all])
    have next : v.pc = pc+884 := bv_reloc_off pc 864 4116 884 rfl
    have jump := Sr.UO.Retry.jump hc.go0At 108 rfl next
    have eq : cell s 0x1a030 >>> 0 = w (pos.nat) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound]
      simp
    obtain ⟨t,run,last,fr,out⟩ := push0 hc (s := v.setPC (pc+884+signExtend21 108))
      (BitVec.add_assoc pc 884 108) (pos := pos)
      ⟨same_bans (s := s) (fun _ => rfl) h.prefixAt,h.one,h.zero⟩ eq rfl rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key1Block.res.st.toState s (key1Block.res.pc.eval s + (pc+888-0x1000#64))
    have step : Steps im s 6 6 v := symRun_reloc key1Block rfl hc.key1At s hp (by
      simp only [Result.obligs,key1Block.res,Oblig.all])
    have next : v.pc = pc+912 := bv_reloc_off pc 888 4120 912 rfl
    have jump := Sr.UO.Retry.jump hc.go1At 80 rfl next
    have eq : cell s 0x1a030 >>> 9 = w (htTree 0 pos.nat) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound]
      rfl
    obtain ⟨t,run,last,fr,out⟩ := push1 hc (s := v.setPC (pc+912+signExtend21 80))
      (BitVec.add_assoc pc 912 80) (pos := pos)
      ⟨same_bans (s := s) (fun _ => rfl) h.prefixAt,h.one,h.zero⟩ eq rfl rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key2Block.res.st.toState s (key2Block.res.pc.eval s + (pc+916-0x1000#64))
    have step : Steps im s 5 5 v := symRun_reloc key2Block rfl hc.key2At s hp (by
      simp only [Result.obligs,key2Block.res,Oblig.all])
    have next : v.pc = pc+936 := bv_reloc_off pc 916 4116 936 rfl
    have jump := Sr.UO.Retry.jump hc.go2At 20 rfl next
    have eq : cell s 0x1a030 >>> 19 = w (512*pos.lf3.val+pos.lf2.val) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound,q2]
    obtain ⟨t,run,last,fr,out⟩ := apply_bit hc (s := v.setPC (pc+936+signExtend21 20))
      (BitVec.add_assoc pc 936 20) (pos := pos) (l := 2)
      (same_bans (s := s) (fun _ => rfl) h.prefixAt) (by decide) eq rfl
    exact ⟨_,_,by omega,(step.trans jump).trans run,last,fr,out⟩
  · let v := key3Block.res.st.toState s (key3Block.res.pc.eval s + (pc+940-0x1000#64))
    have step : Steps im s 4 4 v := symRun_reloc key3Block rfl hc.key3At s hp (by
      simp only [Result.obligs,key3Block.res,Oblig.all])
    have next : v.pc = pc+956 := bv_reloc_off pc 940 4112 956 rfl
    have eq : cell s 0x1a030 >>> 28 = w (pos.lf3.val) := by
      rw [key,w,bv_shr_ofNat_eq _ _ bound,q3]
    obtain ⟨t,run,last,fr,out⟩ := apply_bit hc (s := v) next (pos := pos) (l := 3)
      (same_bans (s := s) (fun _ => rfl) h.prefixAt) (by decide) eq rfl
    exact ⟨_,_,by omega,step.trans run,last,fr,out⟩
structure Saved (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (pos : HTPos) : Prop where
  spill : Spill s x fuel i j pos
  inp : p.Inputs s sk msg
  heap : PairAt s 0x20000 (htShape 3) top.pair
  saves : Fold91.Trace.TopLoop.CacheAt s top.cache
  carries : ∀ lf < 412, s.getMem (w (0x19000+8*lf)) = w (target top lf)
def Preserve (s t : MachineState) : Prop :=
  ∀ q : Word, q.toNat < 80 ∨ (0x19000 ≤ q.toNat ∧ q.toNat < 0x19ce0) ∨
    (0x1a000 ≤ q.toNat ∧ q.toNat < 0x1a038) ∨ (0x20000 ≤ q.toNat ∧ q.toNat < 0x28000) ∨
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x6fe5d0) ∨ 0xfa0000 ≤ q.toNat → t.getMem q = s.getMem q
theorem Saved.keep (fit : p.Fits) (a : Saved p s sk msg top x fuel i j pos)
    (mem : Preserve s t) : Saved p t sk msg top x fuel i j pos := by
  refine ⟨⟨?_,?_,(mem _ (by decide)).trans a.spill.remaining,
    (mem _ (by decide)).trans a.spill.rejected,(mem _ (by decide)).trans a.spill.key⟩,
    Release.inputs fit a.inp (fun q hq => mem q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo hi => mem q (by change q.toNat < 0x6fe5d0 at hi; omega)),fun l hl => (mem _ ?_).trans (a.carries l hl)⟩
  · unfold cell
    rw [mem _ (by decide),mem _ (by decide)]; exact a.spill.salt
  · unfold cell
    rw [mem _ (by decide),mem _ (by decide)]; exact a.spill.step
  · intro k hk
    change k < 4096 at hk
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
theorem begin_run (fit : p.Fits) (hc : At p.image pc) (hp : s.pc = pc+824)
    (a : Live p s sk msg top x fuel i j cache) (d : Mid.DigMem s gd) :
    ∃ t, Steps p.image s 10 10 t ∧ t.pc = pc+1136 ∧ Saved p t sk msg top x fuel i j gd.pos ∧
      PrefixAt t j cache ∧ Mid.DigMem t gd ∧ t.getReg .x2 = 0xfa0000 := by
  obtain ⟨t,run,last,sp,fr,stack⟩ := save_run hc hp a d
  have keep (q : Word) (hq : q.toNat < 0x1a000 ∨ 0x1a038 ≤ q.toNat) := fr q (by simpa)
  refine ⟨_,run,last,⟨sp,Release.inputs fit a.inp (fun q hq => keep q (by omega)),
    Release.pair (a := 0x20000) (b := 0x20000) (s := s) (by decide) ?_ a.heap,
    a.saves.keep (fun q lo _ => keep q (by omega)),fun l hl => (keep _ ?_).trans (a.carries l hl)⟩,
    a.bans.keep ?_,Winner.digest_keep d (fun q _ hi => keep q (by omega)),stack.trans a.stack⟩
  · intro k hk
    change k < 4096 at hk
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro k hk
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
theorem reject_run (hc : At im pc) (hp : s.pc = pc+1056) (cap : j ≤ REJ_CAP)
    (x21 : s.getReg .x21 = w j) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if j+1 > REJ_CAP then pc+1068 else pc+44) ∧
      t.getReg .x21 = w (j+1) ∧ RegsPreserved [.x6,.x21] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have inc : s.getReg .x21 + 1#64 = w (j+1) := by rw [x21]; exact bv_ofNat_add _ 1
  have eq : s.getReg .x21 + 1#64 + 18446744073709551601#64 = 0#64 ↔ j+1 > REJ_CAP := by
    change j ≤ 14 at cap
    rw [inc,← BitVec.toNat_inj,BitVec.toNat_add,w,bv_ofNat_toNat_of_lt (by omega)]
    change (j+1+18446744073709551601) % 2^64 = 0 ↔ j+1 > 14
    omega
  refine ⟨_,symRun_reloc rejectBlock rfl hc.rejectAt s hp trivial,?_,inc,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [SymState.toState_pc,rejectBlock.res,E.eval,BinOp.eval,CmpOp.eval,bne_iff_ne,ne_eq,ite_not]
  rw [BitVec.add_assoc] at eq
  change s.getReg .x21 + 18446744073709551602#64 = 0#64 ↔ _ at eq
  simp only [eq]
  split
  · exact bv_reloc_off pc 1056 4108 1068 rfl
  · exact bv_reloc_off pc 1056 3084 44 rfl
theorem restore_run (fit : p.Fits) (fixed : pc = 0x432c) (hc : At p.image pc)
    (hC4 : CodeAt p.image 0x42b0 Begin.copy4Plus) (hFail : CodeAt p.image (pc+68) Release.fail)
    (hp : s.pc = pc+1016) (cap : j ≤ REJ_CAP) (a : Saved p s sk msg top x fuel i j pos)
    (h : PrefixAt s (j+1) cache) :
    ∃ t k, k ≤ 44 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc+44 ∧ Live p t sk msg top x fuel i (j+1) cache := by
  subst pc
  let v0 := restoreBlock.res.toState s
  have run0 : Steps p.image s 10 10 v0 := symRun_sound restoreBlock hc.restoreAt s hp (by
    simp only [Result.obligs,restoreBlock.res,Oblig.all])
  have mv0 : ∀ q, v0.getMem q = s.getMem q := fun _ => rfl
  obtain ⟨v, run1, last0, _, _, v23, v24, v25, v26, m18, m20, m28, m30, m38, r1, fr1⟩ :=
    Begin.copy4Plus_run hC4 (s := v0) (ret := 0x474c#64) rfl rfl rfl
  have run : Steps p.image s 38 38 v := run0.trans run1
  have last : v.pc = 0x432c#64+1056 := last0.trans (by decide)
  have fr : MemEqOutside [(0x1018,0x1040)] s v := fun q hq => (fr1 q hq).trans (mv0 q)
  have suf : Suffix v msg := by
    refine ⟨?_, m38⟩
    intro l hl
    interval_cases l
    · exact m18.trans ((mv0 _).trans (a.inp.2.2.1 0 (by decide)))
    · exact m20.trans ((mv0 _).trans (a.inp.2.2.1 1 (by decide)))
    · exact m28.trans ((mv0 _).trans (a.inp.2.2.1 2 (by decide)))
    · exact m30.trans ((mv0 _).trans (a.inp.2.2.1 3 (by decide)))
  have v21 : v.getReg .x21 = w j := (r1 .x21 (by decide)).trans a.spill.rejected
  obtain ⟨t,re,pos',cnt,reg,mem⟩ := reject_run hc last cap v21
  split at pos'
  next b =>
    have jmp := Sr.UO.Retry.jump hc.endFailAt (-1000) rfl pos'
    obtain ⟨u,vu,exit,service,status⟩ := Release.failure hFail (s := t.setPC (0x432c#64+1068+signExtend21 (-1000))) (by change 0x432c#64+1068+signExtend21 (-1000) = 0x432c#64+68; decide)
    refine ⟨_,_,le_rfl,((run.trans re).trans jmp).trans vu,?_⟩
    rw [if_pos b]
    exact ⟨exit,service,status,fun _ e => nomatch e⟩
  next b =>
    refine ⟨_,_,by decide,run.trans re,?_⟩
    rw [if_neg b]
    have keep (q : Word) (hq : q.toNat < 0x1018 ∨ 0x1040 ≤ q.toNat) :=
      (mem q).trans (fr q (by simpa))
    have stable := a.keep fit (t := t) fun q hq => keep q (by omega)
    have bans := h.keep (t := t) (fun d hd => keep _ (by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    refine ⟨pos',⟨stable.inp,stable.heap,stable.saves,bans,stable.carries,
      ⟨fun l hl => (mem _).trans (suf.1 l hl),(mem _).trans suf.2⟩,?_,
      (reg _ (by decide)).trans ((r1 _ (by decide)).trans rfl),
      (reg _ (by decide)).trans ((r1 _ (by decide)).trans a.spill.remaining),cnt,
      (reg _ (by decide)).trans ((r1 _ (by decide)).trans rfl),
      (reg _ (by decide)).trans v23,(reg _ (by decide)).trans v24,
      (reg _ (by decide)).trans v25,(reg _ (by decide)).trans v26⟩⟩
    unfold Holds
    rw [reg .x8 (by decide),reg .x9 (by decide),reg .x18 (by decide),reg .x19 (by decide),
      r1 .x8 (by decide),r1 .x9 (by decide),r1 .x18 (by decide),r1 .x19 (by decide)]
    exact ⟨a.spill.salt,a.spill.step⟩
theorem failure_run (fit : p.Fits) (fixed : pc = 0x432c) (hc : At p.image pc)
    (hC4 : CodeAt p.image 0x42b0 Begin.copy4Plus) (hFail : CodeAt p.image (pc+68) Release.fail)
    {l : Nat} (hl : l < 4) (hp : s.pc = exitPC pc l) (cap : j ≤ REJ_CAP)
    (a : Saved p s sk msg top x fuel i j pos) (h : Pending s j cache) :
    ∃ t k, k ≤ 59 ∧ Steps p.image s k k t ∧
      if j+1 > REJ_CAP then Done p.image t none
      else t.pc = pc+44 ∧ Live p t sk msg top x fuel i (j+1) (cache.mark pos l) := by
  obtain ⟨u,k0,hk0,r,pu,fr,bans⟩ := mark_run hc hl hp h a.spill.key
  obtain ⟨t,k,hk,re,out⟩ := restore_run fit fixed hc hC4 hFail pu cap (a.keep fit (fun q hq => fr q (by omega))) bans
  exact ⟨_,_,by omega,r.trans re,out⟩
def Trees (p : Parts) (pc : Word) : Prop :=
  ∀ {sk msg top x fuel i j cache} {s : MachineState} {gd : PairedVerify.Item},
    CacheRange top.cache → i+(fuel+1) = M_FTS → j ≤ REJ_CAP → s.pc = pc+1136 →
    Saved p s sk msg top x (fuel+1) i j gd.pos → PrefixAt s j cache →
    Mid.DigMem s gd → s.getReg .x2 = 0xfa0000 →
    cache.banned gd.pos = false → cache.failed gd.pos = false →
    SimRun p.image s (pairedAttempt searchP (againU fullUP) (skSeedOf sk) top
      (saltAt (saltSeed x) i) gd cache) (SG_TRY-799) fun u y c =>
        c.cycles ≤ SG_TRY-799 ∧ match y with
          | .inr sig => Done p.image u (some sig)
          | .inl cache' =>
            ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ u.pc = exitPC pc l ∧
              Saved p u sk msg top x (fuel+1) i j gd.pos ∧ Pending u j prev
theorem fresh_of_trees (fit : p.Fits) (fixed : pc = 0x432c) (hc : At p.image pc)
    (hC4 : CodeAt p.image 0x42b0 Begin.copy4Plus) (hFail : CodeAt p.image (pc+68) Release.fail)
    (trees : Trees p pc) : Fresh p pc := by
  intro sk msg top x fuel i j cache s gd range total cap hp a d ban fail
  obtain ⟨v,run,last,sv,old,dg,stack⟩ := begin_run fit hc hp a d
  have room : 799 ≤ SG_TRY := by decide
  have work := trees range total cap last sv old dg stack ban fail
  refine SimRun.then_steps_var (M := 59) (SimRun.steps_then run work) ?_
  rintro t y _ ⟨c,⟨bound,out⟩,_,rfl⟩ _
  cases y with
  | inr sig =>
    exact ⟨0,0,t,by decide,Steps.refl _,by simp only [ExecCost.add]; omega,out⟩
  | inl next =>
    obtain ⟨l,hl,prev,rfl,exit,saved,ready⟩ := out
    obtain ⟨u,k,hk,st,res⟩ := failure_run fit fixed hc hC4 hFail hl exit cap saved ready
    exact ⟨k,k,u,hk,st,by simp only [ExecCost.add]; omega,res⟩
theorem linked {body : List (BitVec 32)} (h : CodeAt im (pc+824) (code ++ body)) :
    At im pc ∧ CodeAt im (pc+1136) body := by
  obtain ⟨a,b⟩ := Fold91.split_code h
  change CodeAt im (pc+824+312) body at b
  rw [BitVec.add_assoc] at b
  exact ⟨placed a,b⟩
theorem fresh_at {base : Word} {trees rest : List (BitVec 32)} (fit : p.Fits)
    (fixed : base = 0x4114) (hC4 : CodeAt p.image 0x42b0 Begin.copy4Plus)
    (hFail : CodeAt p.image (base+536+68) Release.fail)
    (work : CodeAt p.image (base+1672) trees → CodeAt p.image (base+4024) rest →
      Trees p (base+536))
    (mid : CodeAt p.image (base+1360) (code ++ trees))
    (tail : CodeAt p.image (base+4024) rest) : Fresh p (base+536) := by
  have addr : base+536+824 = base+1360 := BitVec.add_assoc _ 536 824
  rw [← addr] at mid
  obtain ⟨hc,start⟩ := linked mid
  rw [BitVec.add_assoc] at start
  intro sk msg top x fuel i j cache s gd range total cap hp a d ban fail
  exact fresh_of_trees fit (by rw [fixed]; rfl) hc hC4 hFail (work start tail) range total cap hp a d ban fail
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Resume
