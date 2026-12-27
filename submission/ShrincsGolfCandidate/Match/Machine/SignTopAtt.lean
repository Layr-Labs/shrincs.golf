-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Carry paired digest, rank and acceptance through the signer.
-- Modified 2026-12-16 by ty-perbole. Share leaf initialization between the six lower signer paths.
-- Modified 2026-12-16 by PiHiker. Relink the two out-of-line signer decoder fragments.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.SignerDecoder
import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Dig
set_option debug.skipKernelTC true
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
proof_archive 2458 "zVXNbtQwEL73KeaY0ChKtoC2/yoIDqhCVXvggKrIcbyNW2+ySrzbLQWJEwKOXDhWQkjAE3CHN9knYcaxsz8sbREXolXrjMcz4++b+aJzUVaiD89ksS9rHZ4JMUhywQbg9dG8AZO3r4EFEI3TboQPTN59BobWL/h3C80iY8b85gNwoRRotG83yxqYD5cKgzxl+hV4OS0VnlrzVwCfy3GNBkoLHnrAz49wJJTgWmQ+uitR4Pa4DnFxonOT+fDRk+Th3sFq3ETwcvSwpWM6hd7+jEUbC2xsQ3qB/rLIhlzLsiDjudQ52l5CIRVs74Cu5EgyZUy8LGoYMFmRo8xx22QrU81kAZOrr2fiIjiXxeTqGwUnzwUHFqR2Mzc71Tk8N/g2d0kowzHgnfHdOORsJPDltwt37lEQRAeNSdlL6iHnCS7p//zhqiz74MkGbR+hoaVsgnQQFeNJj6XJqwQvq2yvAcnlXIXuHelPGbzWywFLDxsM1AVgz9j3YdErVQbt8ZTVAo4eSx1WQlfuVNkXJ6xBSPRkIQg7gi9My2GRBZ65VAReegGZ4DITvh/qiiE9LCQSdpOAhbV8IYLesAAOOXdkAYXyWJjJE6nNjh/GNqAXr3IfdhMXa8Gtg9ThL0DmKbGp0Qci1ET+8d0VezSsRnIkwkPsWrxeaFrGY4Z2GqEZyJCQdKm9pcUzjVr7szl3E7xn217Uwboq4QzyM2swzPfZGKleLOYccaeRoAbwZA9X2xCDznGquvF6B4RCQu5G6/ctjxRcVCOmEo7H6eTW5o5F/XqOzZ2W81sPlNSJ7NXU61Tn5P0nE3dKPMI5c4tc7+Pk43zbxr11bU1AvUTOnJIdVKU24oJtrf8XYVqiu9TJDDEhVaLKGXihLCq0+D5gqZQ+b296QL043rv2qqYa54imU+CM58KftWpnbafasMKxog3cMmzcNx0ccpxN7RxSlpmWt6qjSlxG47gbu2+FkyJmXmmrE0Wu7b0p0vb8EmxPm+GBByyzeDKLp7NoY5nRo2VSv1TsW7kfz2v9LSQbQIwZ16QzKUkLQZ+Y6VWipzftDDuNScMOOi1ICto6jaxM5c/iS9KGP2NI4/n4C1JoHCi6KYsImXObWyeNd+wOUXqbJLopSfRXSaImSeSS7CbNTXHeGxlT2MztxzGVOlgO4PGmxRmDrblD/xKk8+cg0w84khwUwz595Wv3JQ/xZerbkk+uN5BPkeYkidxxlKndW3wN7T7YjCu/AA=="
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
proof_archive 2064 "nVTLjpswFN3zFZa6CQJFfgCBjGbRTh+q1KpdtYvRKHJsE1CSAQFppl8z285vzZf02g4JaoDpJJtcc4/POT6+IFWKBN9s0Bx9yesGTd7lzQ8lEKMuml+jW/yAQ4ExVumdIwFbrIeRaYxDHChmkYJX1e8RWswiwgjzdRlJzJgtdYF1mUZRmIiWbVeWqupnc5DlA3zLx1hLTWbsnBpjwcL2KWEzi00DzIhqBTfF/iXBJCL0IChpRA98Ee2zEZ/ZABakl0GfFQpWjmev13k5EqQEShylndTJz6KS9cgWKsKQJewNo0Z3RmO6bFdUUsm6q7TTEzShx30kCElIOqvwtMK8wykTkUqwCKuDy0Iq7cVMnuehCYyV/rMzoyt737qyF6Erk4MuvuZy+ok3anrz7f2HhciUWC+ybb3SzU4Arvk5dVPtRLOrFHoLYeRbyOXzlq+UiyalgIXGQjLoe1WUaJ+pSsHVaGcAn6MbsAoFbAO0R0jkmh5AinUfgGIXOoYBjPQiAtc2AWSO2QcKgMY0AWQS6ANFsWubANLh9GAoBjXdA4hUOveqBwM8Q5m2JyFn29gscrtxO02mikptUbnhQkk0ycRAfvBIB24f6zu4RkudRrFseH6Pnh//cH/5/PikGx+LjUzItC43ebMwc5MJ7Snj9yt1zu7BcReIN2gJoGqPbu3wT7mUC17XhbhrmycxMSK2HNSi+BIteZlW4OngXiumLhILsEfj14ulF4lFsccuONnqBbGM/4JBgYHvH/b//oIcR3PAP7xepym4GnF/hdQDF/8eIxPZ2oeBJsPDDmdwBsVj+w0w8sAylp9tWxPmBRO+9JWf+ivfuLAmnL8="
shrincs_block flag := symRun {} ok 0x1000#64 1
shrincs_block compareCarry := symRun {} carry 0x1000#64 4
shrincs_block highBan := symRun {} upper 0x1000#64 7
shrincs_block lowBan := symRun {} lower 0x1000#64 9
proof_archive 12645 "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"
end Gate
namespace Fields
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
open ShrincsGolfCandidate.CodeW.Dig.M.Linked (finishCode)
open ShrincsGolfCandidate.CodeW.Dig.M.Linked.PairedPick (decodeHmsgFields_run)
proof_archive 4928 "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"
end Fields
namespace Short
open Retry
proof_archive 526 "fZAxawMxDIX3+xWGLgkpRY6I8QW6tGumDFlKBkeW4EJIIHdDf37lky9wHU6Ln8Xje8/OLE66Zz+4vTt0eqy+uuHE5HC7dvtP9wO/wHBBBnxXCS3vuC1SdpEuUrdAUVo8N1lpPdPjnhdwoMDKCDAx/Iwx8GIhAAEO1fvktJAmOiDeaqIKk14QEGt5FWMHkYw+8PQOSvfvR+YCGvtsNmNWDb0yLVb0KSZ7JIcULZYSoE9TAFW4fb/SV6/IcikU1HYQ5A23ZzPY3/7zNs7cEOfusvM039XiKo9849Tzh6TutrZp/gA="
shrincs_block testBlock := symRun {} test 0x1000#64 1
shrincs_block readBlock := symRun {} read 0x1000#64 5
shrincs_block firstBlock := symRun {} first 0x1000#64 4
shrincs_block secondBlock := symRun {} second 0x1000#64 3
shrincs_block rejectBlock := symRun {} reject 0x1000#64 3
proof_archive 13875 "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"
end Short
proof_archive 3817 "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"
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
def stageCode : List (BitVec 32) := [0xfd1ffe6f#32] ++ probe ++ activeCode ++ [0xf49ff06f#32]

theorem loadLShift_length : loadLShift.length = 11 := rfl
theorem loadHdr_length : loadHdr.length = 12 := rfl
theorem stageCode_length : stageCode.length = 10 := rfl

shrincs_block lshiftBlk := symRun {} loadLShiftBody 0x4aac#64 10
shrincs_block lhdrBlk := symRun {} loadHdrBody 0x4adc#64 10
shrincs_block testStageBlk := symRun {} testStage 0x4b0c#64 1
shrincs_block rd := symRun {} read 0x1000#64 5

variable {im : Image} {pc : Word} {s t : MachineState} {gd : PairedVerify.Item}
    {cache : PrefixCache} {j : Nat} {l : Fin 3} {n tree : Nat}

theorem loadLShift_run (hc : CodeAt im 0x4aac loadLShift) (hp : s.pc = 0x4aac)
    (tag : s.getMem 0x1a040 = w l.val) (pos : s.getMem 0x10e0 = w gd.pos.nat) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x4 = 0x1000 ∧ t.getReg .x5 = w l.val ∧
      t.getReg .x7 = w (if l.val = 0 then 1 else 0) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      RegsPreserved [.x4,.x5,.x6,.x7,.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hb, hr⟩ := Fold91.split_code hc
  change CodeAt im 0x4ad4 [0x00008067#32] at hr
  have st1 := symRun_sound lshiftBlk hb s hp (by simp only [Result.obligs,lshiftBlk.res,Oblig.all])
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

theorem loadHdr_run (hls : CodeAt im 0x4aac loadLShift) (hh : CodeAt im 0x4ad8 loadHdr)
    (hp : s.pc = 0x4ad8) (tag : s.getMem 0x1a040 = w l.val) (dg : Mid.DigMem s gd) :
    ∃ t, Steps im s 23 23 t ∧ t.pc = (s.getReg .x28 &&& ~~~1#64) ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x4 = w (0x18000 + 8 * l.val) ∧ t.getReg .x5 = w l.val ∧
      t.getReg .x7 = w 0x21000 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getReg .x19 = w (gd.pos.leafAt l) ∧ t.getReg .x30 = cell s (0x18040 + 8 * l.val) ∧
      t.getReg .x31 = w (recordAt l 0) := by
  obtain ⟨hc1, r⟩ := Fold91.split_code hh
  change CodeAt im 0x4adc _ at r
  obtain ⟨hb, hr⟩ := Fold91.split_code r
  change CodeAt im 0x4b04 [0x000e0067#32] at hr
  have fj : fetch im s = some (.base (.JAL .x1 0x1fffd4#21)) :=
    (CodeAt.fetch_at hc1 0 0xfd5ff0ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have s1 := Steps.of_jal_ra fj
  set u1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1fffd4#21) with hu1
  have p1 : u1.pc = 0x4aac := by rw [hu1]; change s.pc + signExtend21 0x1fffd4#21 = _; rw [hp]; rfl
  have ra1 : u1.getReg .x1 &&& ~~~1#64 = 0x4adc := by rw [hu1, jal_getReg_x1, hp]; rfl
  obtain ⟨u2, s2, p2, x4_2, x5_2, _, x18_2, r2, m2⟩ := loadLShift_run hls p1 tag dg.pos
  rw [ra1] at p2
  have hob : lhdrBlk.res.obligs u2 := by
    simp only [Result.obligs, lhdrBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x4_2, x5_2]
    fin_cases l <;> decide
  have s3 := symRun_sound lhdrBlk hb u2 p2 hob
  set u3 := lhdrBlk.res.toState u2 with hu3
  have p3 : u3.pc = 0x4b04 := by rw [hu3, Result.toState_pc]; rfl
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

theorem testStage_run (hc : CodeAt im 0x4b0c testStage) (hp : s.pc = 0x4b0c) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x30 = 0#64 then 0x4b30 else 0x4b10) ∧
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
  | none => t.pc = 0x4b30
  | some i => t.pc = 0x4b24 ∧ t.getReg .x20 = w (recordAt l i)

theorem scan_run (hc : CodeAt im 0x4b0c probe) (hp : t.pc = 0x4b0c)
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
    obtain ⟨u,vu,pu,rem,addr,ku⟩ := read_run (pc := 0x4b0c) readAt pos hn ((reg _ (by decide)).trans len)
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
  | none => t.pc = 0x4b30
  | some win => t.pc = 0x4b24 ∧ ∃ i < 26, t.getReg .x20 = w (recordAt l i) ∧ WinAt s l i tree win

theorem index_lt (s : MachineState) (addr : Nat → Nat) (key : Word) (n i : Nat)
    (h : scan s addr key n = some i) : i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ih h)

theorem lookup_run (hls : CodeAt im 0x4aac loadLShift) (hh : CodeAt im 0x4ad8 loadHdr)
    (hst : CodeAt im 0x4b08 stageCode) (hp : s.pc = 0x4b08)
    (tag : s.getMem 0x1a040 = w l.val) (dg : Mid.DigMem s gd) (a : PrefixAt s j cache) :
    ∃ t k c, k ≤ 181 ∧ c ≤ 259 ∧ Steps im s k c t ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ q, t.getMem q = s.getMem q) ∧
      t.getReg .x18 = w (htTree l gd.pos.nat) ∧ t.getReg .x19 = w (gd.pos.leafAt l) ∧
      Result s t l (htTree l gd.pos.nat) (cache.wins.lookup (l.val,htTree l gd.pos.nat)) := by
  have hc0 : CodeAt im 0x4b08 [0xfd1ffe6f#32] := CodeAt.sub hst 0 1 (by decide)
  have hpr : CodeAt im 0x4b0c probe := CodeAt.sub hst 1 6 (by decide)
  have fj : fetch im s = some (.base (.JAL .x28 0x1fffd0#21)) :=
    (CodeAt.fetch_at hc0 0 0xfd1ffe6f#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  let u0 := (s.setReg .x28 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1fffd0#21)
  have s0 : Steps im s 1 1 u0 := Steps.step fj (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, u0]) (Steps.refl _)
  have p0 : u0.pc = 0x4ad8 := by change s.pc + signExtend21 0x1fffd0#21 = _; rw [hp]; rfl
  have t3_0 : u0.getReg .x28 &&& ~~~1#64 = 0x4b0c := by
    have : u0.getReg .x28 = s.pc + 4#64 := by simp [u0, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [this, hp]; rfl
  have tag0 : u0.getMem 0x1a040 = w l.val := tag
  have dg0 : Mid.DigMem u0 gd := ⟨dg.pos, dg.leaf, dg.own0, dg.uLog, dg.leaves, dg.owners, dg.words⟩
  obtain ⟨v,sv,pv,sp,m,_,_,stride,key,lf,len,ptr⟩ := loadHdr_run hls hh p0 tag0 dg0
  rw [t3_0] at pv
  have cap : j ≤ 26 := a.count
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
proof_archive 1214 "hVNNa9wwEL3vrxD0kpIljDSyLQX20kNPvaX0UpZi2aOswdkU1wnJr8m1/Vv5JdWXZW2aJrCwM6OnN/NGz60xE92zsX2kiZ2N7JJ9Ho4MP6ZAsssde376PV7ct+PWPLLbG7pun5/+bDY9WXag8SdNV3cGHP7L8GtmZ5+G+Rt1DIWj2G0Y+w4PAMBbwuYDii1zqQRCAlxS6IijXlMAlBmspZIgeTh1bAFgrTRmAYgWjDL5OrfK3ecFm1A2g1EAQV370/2pAPGOAJQrCzdglS0mFu6XU4SKgF7rwd/u0WWhXrc9keV12HUCjScTCA6laHQbBqjtvxO8PkD5jOfn5U7KjG/mA91OdLOWfox0vJ4PjjWXLlJpxwR46smO0SrDcZiv7qwdHt7cgqi1ag1ug+QKEJsQ1u1SlfF9twkrF2wvM1aGanILB627iOcKqUPcrwO98+iAJnDWAAZMJPGrrXTkM5XudOoPvI/9JfRQ89xfNW62DPI+CVdFj1JEFdAjrGFRVSKz+LQT6aoJJy6sXJiqxoWJxbowsnBM2MjCm4znfcYLnvGiytxCr1iCTOhDB9iXn//Xdhj/Y6zi0Z2Vwsbdf1qugroJFj31lad7aSxfW52F1eKsvw=="
shrincs_block buf := symRun {} init 0x1000#64 25

shrincs_block hSub0 := symRun {} helperSub0 0x4d30#64 10
shrincs_block hSub2 := symRun {} helperSub2 0x4d58#64 4
shrincs_block hSub1 := symRun {} helperSub1 0x4d68#64 6
shrincs_block initEnd := symRun {} initSuffix 0x5080#64 9

variable {lf : Nat} {co : List Nat}

structure Params (l : Fin 3) (lf : Nat) (s : MachineState) : Prop where
  entry : s.getReg .x8 = Link.savedEntry (layer l)
  out : s.getReg .x9 = w (leafDst lf)
  src : s.getReg .x21 = w (leafSrc (layer l) lf)
  tab : s.getReg .x23 = w (tabBase (layer l))
  hdr : s.getReg .x24 = (w l <<< 12) ||| (w lf <<< 16)
  cursor : s.getReg .x31 = w (SFit.activeBase l)

theorem params_loop (hsub : CodeAt im 0x4d30 helperSub) (htail : CodeAt im 0x5080 helperTail)
    (hp : s.pc = 0x4d30) (tag : s.getMem 0x1a040 = w l.val) (leaf : s.getReg .x19 = w lf) :
    ∃ t k, k ≤ 29 ∧ Steps im s k (k+6) t ∧ t.pc = 0x50a4 ∧ t.getReg .x1 = s.getReg .x1 ∧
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
  have hs0 : CodeAt im 0x4d30 helperSub0 := CodeAt.sub hsub 0 10 (by decide)
  have hs2 : CodeAt im 0x4d58 helperSub2 := CodeAt.sub hsub 10 4 (by decide)
  have hs1 : CodeAt im 0x4d68 helperSub1 := CodeAt.sub hsub 14 6 (by decide)
  have last : CodeAt im 0x5080 initSuffix := CodeAt.sub htail 0 9 (by decide)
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
  · have pv0 : v0.pc = 0x5080 := by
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
  · have pv0 : v0.pc = 0x4d58 := by
      simp only [hv0, Result.toState_pc, hSub0.res, E.eval, CmpOp.eval, tag']; decide
    have st2 := symRun_sound hSub2 hs2 v0 pv0 trivial
    set v2 := hSub2.res.toState v0 with hv2
    have r2 : RegsPreserved [.x5,.x31] v0 v2 := SymState.regsPreserved rfl v0 _
    have m2 : ∀ a, v2.getMem a = v0.getMem a := SymState.memEq_of_nil rfl v0 _
    have pv2 : v2.pc = 0x4d68 := by
      simp only [hv2, Result.toState_pc, hSub2.res, E.eval, CmpOp.eval, v0_28]; decide
    have st1 := symRun_sound hSub1 hs1 v2 pv2 trivial
    set v1 := hSub1.res.toState v2 with hv1
    have r1 : RegsPreserved [.x6,.x8,.x23,.x31] v2 v1 := SymState.regsPreserved rfl v2 _
    have m1 : ∀ a, v1.getMem a = v2.getMem a := SymState.memEq_of_nil rfl v2 _
    have pv1 : v1.pc = 0x5080 := rfl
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
  · have pv0 : v0.pc = 0x4d58 := by
      simp only [hv0, Result.toState_pc, hSub0.res, E.eval, CmpOp.eval, tag']; decide
    have st2 := symRun_sound hSub2 hs2 v0 pv0 trivial
    set v2 := hSub2.res.toState v0 with hv2
    have r2 : RegsPreserved [.x5,.x31] v0 v2 := SymState.regsPreserved rfl v0 _
    have m2 : ∀ a, v2.getMem a = v0.getMem a := SymState.memEq_of_nil rfl v0 _
    have pv2 : v2.pc = 0x5080 := by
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

private theorem init_frame (pc : Word) (s : MachineState) :
    MemEqOutside chRng s (buf.res.st.toState s pc) := by
  apply SymState.memEqOutside
  have avoid (a b : Word) (ha : ∀ r ∈ chRng, a.toNat < r.1 ∨ r.2 ≤ a.toNat)
      (hb : (0x1000 ≤ b.toNat ∧ b.toNat < 0x1060) ∨ (0x3600 ≤ b.toNat ∧ b.toNat < 0x38d0)) :
      a ≠ b := by
    rintro rfl
    simp [chRng] at ha
    omega
  intro kv hk a ha
  apply avoid a _ ha
  simp only [buf.res,List.mem_cons,List.not_mem_nil,or_false] at hk
  repeat' rcases hk with rfl | hk
  all_goals simp only [Addr.eval]; decide
theorem init_loop (hc : CodeAt im pc init) (hp : s.pc = pc)
    (tr : s.getReg .x18 = w tree) (a : Params l lf s)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t, Steps im s 25 25 t ∧ t.pc = pc+100 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      t.getReg .x8 = Link.savedEntry (layer l) ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  have step := symRun_reloc buf rfl hc s hp (by simp only [Result.obligs,buf.res,Oblig.all])
  have m := init_frame (buf.res.pc.eval s + (pc-0x1000#64)) s
  refine ⟨_,step,bv_reloc_pc0 pc 100,rfl,rfl,rfl,rfl,rfl,m,a.entry,
    ⟨?_,?_,?_,fun i hi => by omega,rfl,a.out,rfl,rfl,a.src,rfl,a.tab,a.hdr,rfl,rfl,rfl⟩,?_⟩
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
  · apply Buffers.init
    · exact table_keep_high ro (fun q hq => m q (by simp [chRng]; omega))
    · exact tr
    · intro i hi; interval_cases i <;> rfl
    · intro i hi
      have max : (row91 (layer l)).m + 3 ≤ 10 := by fin_cases l <;> decide
      have : i < 10 := by omega
      interval_cases i <;> exact tr
    · intro i _ pad
      have : i = 6 := by
        fin_cases l <;> first | change i < 6 ∧ 12 ≤ 2*i+1 at pad; omega
                              | change i < 7 ∧ 13 ≤ 2*i+1 at pad; omega
      subst i; exact ⟨rfl,rfl⟩
  · intro i hi; interval_cases i <;> rfl
  · have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
    simp only [Trace.Cursor,Trace.first,low,Bool.false_eq_true,if_false,Trace.wide,
      Nat.mul_zero,Nat.add_zero]
    exact a.cursor
theorem shared_run {callWord : BitVec 32} {off : BitVec 21}
    (hsub : CodeAt im 0x4d30 helperSub) (htail : CodeAt im 0x5080 helperTail)
    (hc : CodeAt im pc [callWord]) (dec : decodeInstruction callWord = some (.base (.JAL .x1 off)))
    (target : pc + signExtend21 off = 0x4d30) (al : (pc + 4) &&& ~~~1#64 = pc + 4)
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
  let a := (s.setReg .x1 (pc+4)).setPC 0x4d30
  change Steps im s 1 1 a at jump
  obtain ⟨v,k,hk,sv,pv,ra,sp,tv,iv,kv,m,args⟩ := params_loop hsub htail (s := a) (l := l) rfl tag
    (show a.getReg .x19 = w lf from leaf)
  have data : Input l lf co v := by
    intro i hi
    simp only [NodeAt,m]
    exact start i hi
  have ini : CodeAt im 0x50a4 init := CodeAt.sub htail 9 25 (by decide)
  have ret : CodeAt im 0x5108 [0x00008067#32] := CodeAt.sub htail 34 1 (by decide)
  obtain ⟨u,vu,pu,ru,su,tu,iu,ku,fr,entry,g,cur⟩ :=
    init_loop ini pv (tv.trans (show a.getReg .x18 = w tree from tr)) args hl data
      (table_keep_high ro (fun q _ => m q))
  have back : u.getReg .x1 &&& ~~~1#64 = pc+4 := by
    rw [ru,ra]; exact al
  have ut := Steps.of_ret ret 0 rfl u pu
  rw [back] at ut
  refine ⟨_,1+k+25+1,by omega,(((jump.trans sv).trans vu).trans ut).of_eq rfl (by omega),rfl,
    su.trans sp,tu.trans tv,iu.trans iv,ku.trans kv,fun q hq => (fr q hq).trans (m q),
    entry,Trace.Compact.leave_gen _ g,?_⟩
  have low : Trace.isTop (layer l) = false := decide_eq_false (by unfold layer; simp; omega)
  simp only [Trace.Cursor,low,Bool.false_eq_true,if_false] at cur ⊢
  exact cur

theorem enter (hsub : CodeAt im 0x4d30 helperSub) (htail : CodeAt im 0x5080 helperTail)
    (hc : CodeAt im 0x4b24 activeCode) (hp : s.pc = 0x4b24) (tag : s.getMem 0x1a040 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    ∃ t k, k ≤ 78 ∧ Steps im s k (k+6) t ∧ t.pc = Link.savedEntry (layer l) ∧ t.getReg .x8 = Link.savedEntry (layer l) ∧
      t.getReg .x1 &&& ~~~1#64 = 0x4b2c ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x20 = s.getReg .x20 ∧ MemEqOutside chRng s t ∧
      GenAt (layer l) tree lf (leafSrc (layer l) lf) (leafDst lf)
        (startOf l co lf) 0 (fun _ _ => 0) t ∧ Trace.Cursor (layer l) (Trace.first (layer l) lf) t := by
  obtain ⟨pa,call⟩ := split_code hc
  change CodeAt im 0x4b28 [0x000400e7#32] at call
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

theorem active_run (hsub : CodeAt im 0x4d30 helperSub) (htail : CodeAt im 0x5080 helperTail)
    (sites : Link.SavedAt im) (hc : CodeAt im 0x4b24 activeCode) (hp : s.pc = 0x4b24)
    (tag : s.getMem 0x1a040 = w l.val)
    (tr : s.getReg .x18 = w tree) (leaf : s.getReg .x19 = w lf)
    (hl : lf < htN l) (start : Input l lf co s)
    (ro : DataAt (paddedFoldTable (row91 (layer l))) (tabBase (layer l)) s) :
    SimRun im s (PairedVerify.NewRow.htLeafM l tree lf co true) (78+((savedCost l lf).steps+1)) fun t y c =>
      t.pc = 0x4b2c ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x20 = s.getReg .x20 ∧
      MemEqOutside (Trace.frame (layer l) (leafDst lf)) s t ∧
      Trace.Recorded (layer l) lf y.2 t ∧ y.1.length = 3 ∧
      (∀ i < 3, NodeAt t (w (leafDst lf+24*i)) (y.1.getD i 0)) ∧
      c.cycles ≤ 85+(savedCost l lf).cycles ∧ c.calls = (savedCost l lf).calls ∧
      c.blocks = (savedCost l lf).blocks := by
  obtain ⟨v,k,hk,sv,pv,mode,ra,sp,idx,fr,g,cur⟩ := enter hsub htail hc hp tag tr leaf hl start ro
  have run := Trace.leaf_return (l := layer l) (base := Link.savedEntry (layer l)) (TreeT.leafSpace (l := layer l) ⟨lf,hl⟩) hl
    (Trace.Compact.sites sites.bank) rfl (sites.fold _) (sites.ret _) pv mode g cur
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
  t.pc = 0x4b2c ∧ SFit.treePost l true s t c.cycles ∧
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
  lshift : CodeAt im 0x4aac loadLShift
  hdr    : CodeAt im 0x4ad8 loadHdr
  stage  : CodeAt im 0x4b08 stageCode
  hsub   : CodeAt im 0x4d30 helperSub
  htail  : CodeAt im 0x5080 helperTail

theorem cached_run (hc : At p.image) (fit : p.Fits)
    (d : BitVec 21) (dec : decodeInstruction (p.exit l) = some (.base (.JAL .x0 d)))
    (target : Starts.pc (layer l) 56 + signExtend21 d = 0x4b08)
    (hp : s.pc = Starts.pc (layer l)) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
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
  have tag' : (t.setPC 0x4b08).getMem 0x1a040 = w l.val := (fr _ (by simp [Starts.frame])).trans tag
  obtain ⟨v,k,z,hk,hz,tv,sp,m,key,leaf,res⟩ := lookup_run hc.lshift hc.hdr hc.stage
    (s := t.setPC 0x4b08) rfl tag' (digest_keep dig (fun _ _ _ => rfl)) (same_bans (fun _ => rfl) (a.keep (protect fr)))
  rw [hit,Result] at res
  obtain ⟨pv,i,hi,idx,winAt⟩ := res
  have act : CodeAt p.image 0x4b24 activeCode := CodeAt.sub hc.stage 7 2 (by decide)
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
    exact Release.pair (a := heap l i) (b := heap l i) (s := t.setPC 0x4b08) (by omega)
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
    (target : Starts.pc (layer l) 56 + signExtend21 d = 0x4b08)
    (hp : s.pc = Starts.pc (layer l)) (tag : s.getMem 0x1a040 = w l.val) (inp : p.Inputs s sk msg)
    (base : s.getReg .x3 = w (dataBase p.runtime)) (tr : s.getReg .x18 = w (htTree l gd.pos.nat))
    (dg : Mid.DigMem s gd) (a : PrefixAt s j cache)
    (empty : cache.wins.lookup (l.val,htTree l gd.pos.nat) = none) :
    SimRun p.image s (PairedVerify.NewRow.coefsM (skSeedOf sk) l (htTree l gd.pos.nat))
      (Starts.steps (layer l)+182) fun t cs c =>
        t.pc = 0x4b30 ∧ t.getReg .x2 = s.getReg .x2 ∧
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
  have tag' : (t.setPC 0x4b08).getMem 0x1a040 = w l.val := (fr _ (by simp [Starts.frame])).trans tag
  obtain ⟨v,k,z,hk,hz,tv,sp,m,key,leaf,res⟩ := lookup_run hc.lshift hc.hdr hc.stage
    (s := t.setPC 0x4b08) rfl tag' (digest_keep dig (fun _ _ _ => rfl)) (same_bans (fun _ => rfl) (a.keep (protect fr)))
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
def skip : List (BitVec 32) := [0x11c0006f]
def key0 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x000e5e13, 0x00018eb7, 0x060e8f13, 0x200e8e93]
def go0 : List (BitVec 32) := [0x0500006f]
def key1 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x009e5e13, 0x00018eb7, 0x058e8f13, 0x100e8e93]
def go1 : List (BitVec 32) := [0x0340006f]
def key2 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x013e5e13, 0x00010eb7, 0x040e8e93]
def go2 : List (BitVec 32) := [0x0380006f]
def key3 : List (BitVec 32) := [0x0001a1b7, 0x0301be03, 0x01ce5e13, 0x00010eb7, 0x000e8e93]
def go3 : List (BitVec 32) := [0x0200006f]
def push : List (BitVec 32) := [0x000f3f83, 0x003f9313, 0x01d30333, 0x01c33023, 0x001f8f93, 0x01ff3023]
def joinPush : List (BitVec 32) := [0x0240006f]
def set : List (BitVec 32) := [0x006e5313, 0x00331313, 0x01d30333, 0x00033383, 0x00100f13, 0x01cf1f33, 0x01e3e3b3, 0x00733023]
def restore : List (BitVec 32) := [0x0001a1b7, 0x0001b403, 0x0081b483, 0x0101b903, 0x0181b983, 0x0201ba03, 0x0281ba83, 0x00001b37, 0x00010bb7, 0x040b8c13, 0x00018cb7, 0x100c8c93, 0x00019d37, 0x00fa0137, 0x03003303, 0x006b3c23, 0x03803303, 0x026b3023, 0x04003303, 0x026b3423, 0x04803303, 0x026b3823, 0x020b3c23]
def reject : List (BitVec 32) := [0x001a8a93, 0xfe6a8313, 0xb6031ae3]
def endFail := Release.fail
def code := save ++ skip ++ key0 ++ go0 ++ key1 ++ go1 ++ key2 ++ go2 ++ key3 ++ go3 ++
  push ++ joinPush ++ set ++ restore ++ reject ++ endFail
structure At (im : Image) (pc : Word) : Prop where
  saveAt : CodeAt im (pc+860) save
  skipAt : CodeAt im (pc+896) skip
  key0At : CodeAt im (pc+900) key0
  go0At : CodeAt im (pc+924) go0
  key1At : CodeAt im (pc+928) key1
  go1At : CodeAt im (pc+952) go1
  key2At : CodeAt im (pc+956) key2
  go2At : CodeAt im (pc+976) go2
  key3At : CodeAt im (pc+980) key3
  go3At : CodeAt im (pc+1000) go3
  pushAt : CodeAt im (pc+1004) push
  joinPushAt : CodeAt im (pc+1028) joinPush
  setAt : CodeAt im (pc+1032) set
  restoreAt : CodeAt im (pc+1064) restore
  rejectAt : CodeAt im (pc+1156) reject
  endFailAt : CodeAt im (pc+1168) endFail
theorem placed (a : CodeAt im (pc+860) code) : At im pc := by
  constructor
  · have h := CodeAt.sub a 0 9 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 9 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 10 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 16 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 17 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 23 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 24 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 29 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 30 5 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 35 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 36 6 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 42 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 43 8 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 51 23 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 74 3 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  · have h := CodeAt.sub a 77 3 (by decide)
    rw [BitVec.add_assoc] at h; exact h
shrincs_block saveBlock := symRun {} save 0x1000#64 9
shrincs_block key0Block := symRun {} key0 0x1000#64 6
shrincs_block key1Block := symRun {} key1 0x1000#64 6
shrincs_block key2Block := symRun {} key2 0x1000#64 5
shrincs_block key3Block := symRun {} key3 0x1000#64 5
shrincs_block pushBlock := symRun {} push 0x1000#64 6
shrincs_block setBlock := symRun {} set 0x1000#64 8
shrincs_block restoreBlock := symRun { noAlias := true } restore 0x1000#64 23
shrincs_block rejectBlock := symRun {} reject 0x1000#64 3
structure Spill (s : MachineState) (x : BitVec 256) (fuel i j : Nat) (pos : HTPos) : Prop where
  salt : value (cell s 0x1a000) (cell s 0x1a008) = (lineG (seedOf x) i).val
  step : value (cell s 0x1a010) (cell s 0x1a018) = (seedOf x).2.val.val
  remaining : cell s 0x1a020 = w fuel
  rejected : cell s 0x1a028 = w j
  key : cell s 0x1a030 = w pos.nat
variable {pos : HTPos}
proof_archive 27261 "7V1bj9vIlX6fX1HAYhBpmuGQlLqt9rhteBw7ya49NtxOgsDwEpRYkmhRpJqk5O62BwiwwCB5W2T3PXlYYLO/YN/3p/iX7DmnLqyiqFu35xLsuj1uslisOnXqnO9cqlhTTXle8DkroxUPi2XGOtMRu8seViyZs8WoC/cLuC/dxYidQcHR4MTrfsbgTyeC8qfJirMFK1k5Y/Nywqp8wS7ZeMlTlrC3bBSNphzaiKHqsyR2f5FMnmFnbBJ32V1q5uMf/4VVDjuv+KLEPkvme/i3gif/ySrdr+8PPCo6XyRpCo+Nbiaxu8hLfEpNMgadPL54vqzKJObsdce79CPP8xz63Rt030Avqv0Jr17yCXMvA+inNG/vnrHhFTSY8oqt8A559HWaj2ZuwUu3rNwqP6+iikNrHfvZYuTyVZTCgyPWEUz7OXQONPzDSb+L/JtCfYb8vmsO/RR+RFdX85fLLCw4NFn3y4pxyqYjFwtghkoGc9MhGhkrk/mC5Vl6xV6/5OUyrdx8mCaT0rEoc55joRulqbya5mlcOg/juCCKncfiV+QOo5K/oZZjPgI2aqLTqKyA6lUtEacnxKuVIDfMx2MoZjBm1vd7AcPnQLh6/+0SCIX654X7m+fuS14VVy6V4cBmyQIGFgz6NFTsSr0241ckhzBBKEIdc6oCYHMQ9JG3QNI7KQ9uFlViElnxjr2WQ/qK8ctoVDGqAo0XfJxknH38y99CB+bDrYooK4lI5+uk+i0fuVEch1FZwkTgqGAwQJ4D9SOYB2Cz78iLAC5AlaIkS7IJXb/lo4rHDpD+8S//5TyADsYpXEGvo2mUTbgtpyFM6AqeCfrOr+YkXO7crhOC2GdstmJT+O+CTS/Y2X0mZYAYlS9p1PAgZJ2nCYgptBCWQBMIcp65AbK225QZW0r0a6M8k3dZXoVYkiWpkxfhOEqBmQw4DHRQY8UI2FsSWe+SakoT+GGPf+99dV9qbZFkVZGrQkHday2a1BkM7rNKQtYwqfZCLN/rBV32fsYQsL6Jqm+hxgwuZ+weC/7ZH0g4m+LjCF4Riopg87f6vu9Bw4YMSskbkLzN4BlISdF4eEoPo81IN4CfNZzzTvoGko04gV0nOhp80Zl9iegB9ai0tEs/fPjAOj7oALt37x7Q+jmV1i19/OMfQF7ust/lRezA1cc//RWos5r4+N2fBSKihl0oPBQ3Cg1Jxjg21OnYnLh//z476VLvvS5o5DorrM5Ug4y0E1jrIAu1fv4SZR+m+CHDiQOUY/mcTyINQ6N8mSEO2UR0AZNhitnnDPhwxpAJBgRgJ+8cAKp8DJVCqgrXYVoZHbxpgIINxbyykZhXCohBvZsQiJIHGAi8oVmFdxAEHoQCA/7nv7eAtuznEMz+OsmeL9SlRq5rXuQCxzmygF/IG2JyNBrxsvxtlCYx8gF+T7KBwQu6XGZj6JA9e/zs+cvfh1///tXj86/qybBHgYLpaOiS9jEUQmQPCmENSb3pMBwSABAXo/d3DojwvxU8Xo74rysyX0CeQJULll00Qe8HIfSNlvFkHGYgpxkUKQxbLMvpniDmgXF7n4EuDGsYQ/chQxg7aQGxgW+D2CDwEMSm+P5QFnnHA6qi72vvbguedVKe2c96Hj0bwrMRqaVEqCEVZ5sh8A78bIJABX6ikU525Hc3IGPWbThvg/2ALxOYp8qG+yMglG5yR3qe8EIyA3mAYRrZgEE2jm5sZReUZk0UhVqEooByhHPlNJVYxy/Id0B9lv6coeY1JMLLzjshsWD6JwXzpaorigEV7wpOWVy0yfiGOx+/+1cmtULAbJK9VVRtQ9990JlpkrRrjnq0yTW3nzVdc1SsvXzzE/hZ981148oiYMHevrlF2ifGeQdlTs1kWRXLUZUX5Fh9GuzfHBD4HuhfS0SArEZziPEd1NgzJnibJ9kLwdTeiRkWHOi5U5+9E2GBTSMsfXHCkxWBTdictZWz1bDZ03hjg6E0GCbOAVuBIW2nnObvlCKRXqBjIwBxyMZFPidv3rTppi4DBvltg6xB80ca6pqMGvax8w13QcfmgDXd7Xyoh1EjkcUT0/pHLBsKdRCsWJkw38KGH5ED2dBRV1HtK8QQhiUZzPB7ywcQFh9DGQx/lXnX9wTYEcE1WGfE7khbO4XaN8LsabShfPhGB7EZt6I18KuQ+FmT+I9/+g8jymoLzt4VScWVW3HzcEi2NkbP5nbxEDpBYhhIMV6mimLp68CAgdIIys+w7hlEI0AUFZdYXBtNCbLwBG6GV6EIpMtojiNOvxSRDPwSAo2Thc8c4okSLqDraTn8RZgXzZJymoyrp3xcrVXN4O08T10I50f5fC7EUPc/pTFBz1SMbv5yCECfSo/7NQzdnecxTvnM8CvgLQ84Afx7U+ckaCAYi90TIRm6nHj/c3EHnPeks6Qsu84ncJFN4B+4kRTgzlSqt3ZKzmr9wMzkGaOJTMVEdoa6ZKZKLDu3dqlVkoDHEru0VexkKcEPyFcIRDnSAR3yC/C/RMokTMao2e58UdS9EaeRC7OumBFRNS9q5X+XZOGM84UMFF6g8bskP0NlWYVoUx0h3JEjXPq+RwoWkUuNSGE6/t7lcCCyHY0qPI6oGFRAjj6qh2zkNP5Agt9zQEcTML+poMbFm64L4DaBycO237a47oq8Izb4IkWOrgH8ljZ1a79LMsxQQYNp2wtazYQlACcN3Y58WEVJhs4DWttsOXfiqIrAJ6Dc2QhfhTmkqgLKZE3BYOFIp6BU2huS7ge29JlBlYv1wymPYOYwcReBXp3dZ9RKxDpukhVsCnIDEIJRlWwFCKDwtsskVTWMRrGQg/c6m/X+sqRMPLBAoircfh3FVIJQc1muCwfi62UpmelYAj5ryvYMszW6xYpaNLgK0XaV5BkWoqpC2QeWJSkOsyqSVRKlVIReKLvEWgmyQCsYcUnQQelGyvMhpYZPA8yfur7FfJvtUzeA59AwXgSC1TMGlkTxema+hAwVHvGy4OwFz+IkA78D2fgMBAe8SrL4gAdvNcaTRGnNeyQWNvA2X7B3U15wIHehtNJS0M5bDFzpfRQ8MshCPmEyfUtH4Dl6CGYFz66g5EASDaFOVFRiylswAcnGGX9Lb798/I/ho4cviGw5Zl0V5hM6Bz7DX8UoZ+oOe/hP4IhSAlvUD3fouyoydOguwAy3gIRmVc+q6omqOEGoikoS6L3OlPQOy7uuL6fWiA2t59gMtiSIEU37OLMxH7NHwsfr4DpPc1LlpIkB206AzB7es3LAcH2qEFLV2OIZ6CmKFov0KkR7v1+GujmJhtwI/X2fascpja54IQ10IMwpXPW0nrfnqTvJWL4BNGbs2A++wHWSdNxzwU89EtcBXjMOBogZD7u70kKNtqU7J9qR3OzeLBOuJlOu2Ulx0YyqJKOEhrrzqJgh4aaDRcKIfrE5wns4fsodyMKkfKoTM5Gu3JOV+2blnqqMCYgZlt+cs7IVXJxab6iNjYpGy0+W7pN0JWfgpC1SkDx0maz8jQgPsC97ocMs6nt2a/jMbBB9MMuEVhh/OxiWS6d0XEhLqtZoQAFA5oFi6B+lE8VIZ1podu/W5ICeYZfaWyMhsEvuademzjwZ1G5hgHCi4tp3j0XX2k+KqbvYcIK6deAR16YxFgjChLfXqb3PHZ5lvYIhoPnIp26DEwGXZPf1bPk13Ooyr8ZVVZYLD1g7Bx1aAoThCWxWFhEzgMoghm0kCeOzoSHvgIYQpuHF2mvV7ezZAAhOqQQIw0aDlSBFIhwcF+tZICGF2IVaG4XpuWB2xqdeaPyKXJDda0K00HlR50JlcCJgWC13fjCXM2u65JzKxBMW2J6MzMfWrgxNme/ApGqjSuZx6u14z6P3cBLxRWC+HrEY8DWbXpvEPb5QNpaSvQ+LiZidlbSIyL6VihdZ51osKXaaAk/hltReVNHrbSHWg7CLz9C1IHq6Zk6m2YgIDQUmYWFnC7B28QUrO7xx3B2SLupdMuBBaJLRCetIXSHiNXjFcio6HYMExyTh7l3ttwVdmPYMERLYe/0lEO5cfw7/1pElOlZEhFhgV7WFE2ym4PUbFBtCJIkxJPznDOU1vzAvwbuJ3fkMQou3j+XqkxzXNaDXNtP08bt/l5mwvVm47orvYKUnWMlMHhps6xlsuzZZ1dvOKpFM/uEkvX+IpAcbJL3fJulC/A3uNOTaXDr09lw3FK5l0+ff5S3KPTS7XT+1uCgrblod7KgVxhsuB97MD/QafmC72VWhW8P+SluLkNq0yQDP2ljBOzGtX0zzosKNRWg+xP6iVi8JswQNT6leCSbLuRb/1ZvuzMXcobpFtkovqyGN5nKfuqapxGkyBi6sxyY3KcWgNG6klWMltUgNSO0GooHs7NqqTtQe5lQZ427tiQGFxsgz2naoXpfP1PCz667lORm5DbVuXgfoiiLtE5k88zekG8L93UAZ8NskBCYJ3lYSvNuTsNlb0/2IDmI2jXUH8V4d7OufoYvWVEPpMqm0AmacUx6Wy9GIPDTURekRqZRm+/p2u7tkz6Ltb8neqCvZJYAB6S0pu9Be2RRuK2pzum7vZjYaqW0HatCWNIWqsd5cbR4FTWCZHTHn+zpwBrlqR4PJyx6mTa/36qx/684C0ZlpEv3v1SROq1cFhxlgB9lGf1/beDz4YW2j//dtG/0NttFv2EZg6y1to38L2+jbFsvfZRuR2pvZxk09/b9t/GnaRqEzmKFu4ooUJuwqFXaCK2uBdilOVmSWeDrWb2BsKbTt01td2w76pKPTas0ItljQhr32THsNBupm9npznuN7NbngX+wwuVDj/4jJxUUWfplULx7hLjoZRZubImRcTdoJFY7YPKpGU5aKbNkHEHWQQuAeXPp0CSb2Awvo8vgELilBeDrwtHVHq9W6V9ZYF9E7MfoNuy9phetUbZVttf/K9kvMFV8MCROtTP7mD5f6+Pf7XsbYYk9FBU+vXXhtCx2etdAx9HVtX9Y+PTVq+3bt4JBFlAtVG+HpS1ymOF1PQIFkmA1aCw+/evVCvN3YhHrRazRM7pnZ6K5mQE14ARXlXheZO9LbSUEGvE3bSe1nze2kINGN3aSS5rKitfedG0p182pDKRY0N5Ru2VJqkVdvKX1jkJLxS3vD5mnQb9uvidpJ2zXxuUiw7bFfc5IjuQOP6MeujG1AF+uahV+NeHa+yVjTYfZ3G+W0sPczkza8MXgiEmVtfuW4cPJlZXiUHvqEHVplWOGHHALKkBlHZTLJHl9WgA6BD0Ppal+tbWMpcmeADieqq1CFbp20x61a4ZBSj/S07KoVEIA33KdooKtDnrMjfGqkFEaJXFS815shQqeD8mRseVVmcn2466LtbxFtf4toB4Nbi7bfFG3/MNH2Dxbt46BVtAExhGgfB4eINpIr3thTtE83xI03lXFF634i7m8Q8ePAFvHjYIeIw5iPg78jEQ+2iHiwRcSPT/YV8WP4aRXxoCniwWEiHhws4ndav79FL6rv+ycMnx8g4kju8ckBIu5LGd+2NneouDsXwZs95bzeZtMu63dOGrJ+skPWgV1Qx5J18mvPWKBfPETk7fSCkPdPKeu9LbLe2yLrA+/Wst5rynrvMFnvHSrrSG6rsA88IexU4QBpR4J7hwC6uTim9kYdLt29TyTdOFxbvHs7oJwY1Ata5bv3U5DvemPmOcxDDHRioBYVFdLQskWzxG1Q53xU8Oqf+BUU4DkUUIuXZTRRCV08lwJqQWQ15+6rfAHVLjGxRAxiAem7Pk5C5fWIQSJ6WNvqWdIpFHflaRSleRqFiMWSDHtcuL/OFsuq1CdkYAjDIzGkpHgolsUDyiiAk3A+jRYcP/kDet0FVMCegAtIxxMIZU5991URjWgIT3OoQ/tQqRV8Q+0xHUVFkdBLtD97LLavOcbniiLhfCqSD+m4K7+hqaICP2xEbkEhBfkQoJYQKt1iL+VAJEs6rfsoIS62dl2ejriHG77+JuZNntyx/R0600P1EXi76gcD2tNl9uHtfOlkzI9j8RbcjSPvJjtCSaBdkY4ZJxXJx5OEBBs3HAp533yaiva6OnNo7G49NSWjhIt6v9r8fv3Jj04Qwl+R8KNWW7cWRS6Ju3G6RU3GjhfkERi7q8pDMqjhlzzlEJe7idAdZFWENwKDVApzTow2Mqr2y6g+ek2ApKJeE1C3GtsMAHsQQmeoo6K5iE5bKdWsUf9pzqaJTYLME66LDCUEE/2ZgLnxWTHwQaiY0Ylcpbu0yVnbe5nJQHukN8WssdRZK9EZPMVlPKjkE7dY0U59nXrEPLu50QU3qPa90xNxVIhgKdo05J3ueFeS1k7PHvCC/myCT5JMJA8biqdyiQs3mYO9+OHPPFId7z74aId6r52CZOQW1S5/bMcgqoKX2s5B0gin4KLVUSkXaLbLKhrNpLeiT5ESq20Ri+01s4s6UTzF6waM12l1hHQTXsnFojULnGR0KaONmwswIl04+2EIkfWjgUi4gQQLI+SC1VaQUL2gxyY6ATz/XZJlvHDjZMLLKlTLUqLzUAJYS+c0nzU4y9m9kYrrr3i+Vx1vo+wW/SvIELZrv8M5fHIg2761EbBxGfiN3QE+OVxvNy8m9ODHggL8wAJX5u+rtsUXAtT9yUB+VjAyT8io1voTSwzYKBSXyn+I2Wv38sTBWvXJaOTNOfsdhpFko7XhHTH6+LbutT4MA/v5qu1r9ZD51skYrS3Cr0G/f3Kn3/fu9O54p8fH/vGpJ/qiX7iL1WZUHZ5JiRVzFByjxMKs1d9fZ6P2r6CtAjokY7+DKtQuWKDnqI3sLvtcLPQC7QbhwbG1C3fjcURCRq0gXBSpMFx+gIfuHY6NWtUftheWDOD7JQsdM8wTir/txJzFyDGIoEh+/QP4R/OFuhxm6hNYB674hZNAI1levZGfoTdDVlqf5Rf1kWlrMrHOVb8hDKFuwxiJOJiHPhIRCKLl0T6zwqc0mjdgpGV6m7Go3WmtHpz2PUZZCA3ZjSMAWNg1cKas4OLGzgmuL0qYaf3Y78DQYstHaCZWsZkDaEtaNBDeScOZmcGPudDZjl6/wD0m6qWKZWLjECUPEM+0F0RdSMer3f8xCF0/uVHyeFOibO3x+iExJzsPiamHHvTw73rCzOymVlcq2/vEmCapjbzZhgNZUCpbD2Q5wQNZBgMht8aBLHRCwvopmp4/wEM08ZwGtBQrA1lvfmrh4ecWWvxZ48hNDi887PhC/Khsz8MKVU51OUZBWY5Br4BtlKKqj0zS8G4eEdn4YL11zdqAInJucbuT6zNrX83mav5+1YL9qvUa1ayQgeNnMj9zRhleTzCslBGD4WUB2JHkIoo1EwgKqpGt2BLcU254qL4frntbOqulg9s9HDRsyYijR1stS9mh8uzHUZJikhF0kGfxE7h7qJu2LW7opIDO49Tp1KcMFVxBO3SmvizTZ7hgGDZ8Y+dAWyiSppajLmS52B/DRVP24GxqNJcdk551KvD8mKFxCMceIRjot4rA1OeQRgCmksOU9dCmrRGVWQsJ0TAlNI5EUILWTe+f2xqG1Y1QEpo2ldrb79b33IXGosMBDr+kuOYxSSoGkUQ+SrgjLymgk9cU0DlInSqRQZnxwd56rkdzDQABdIbiN8d+hE8CeV6s4jjoTHv2TIjlpqfreTtUwFs2uvvp7TsQn/abX/X+Cs9C09JdkP9nbfd3RNlpS5nfVtG3ajaU1UyXOWamyzyKQyLI3o6b3qYmHa19tqptCyr39es2bnVrdef6wU/InduyGc4E/MJZLDEVhdooYV5vFsRMVEofn5up5oZ9mjnTGRqpet3N9MrHYvVtsSTT1DHBbG1LrZFJ6RJ2fWatgxF6i7Mwihq65coXLrfgNpHSXvMytlc2l1veb0lBfgtPG+s1UDSJ5dITj3/Li2R85f664vNvhc7SatJLCrP0chItbCRHtDqGU3LGnoVPXp1TsSWVVFI20pbf/VmEnO1iqhs105fQyvpJJrqlRkZVdtqevFTvqM3iWQZEyG7OGDmB4nwjeo7q3PpcjCBBR95QiM6CmPiwAvYtgFIeFaPpC5COCUjVb2Au0vQ3L2h58pzz+PkYRk7LevUKa4pROv3GGuwS2NDFIakE8vkvw1cvf//zO3gSKMrZkl2xUX1eCozLHV2NUhAXnIW6NimX8Cau1Ik86s8HRicOlckEJdZS1yXQApKJz7rNN+SBSj8ze1fYQRDm0OWi4CtHV6VbobuSqSmRtlyDOQNX1B8lMcs9JAbaVOi2RMyDbmuQBkWeou2vhGLtE2CLqnelLi6oUGDlE2yNShqnSm3RQyGnhdSqKkoJRUR2HBGC7IiFRysjxb5ywPA58cRKs9erGRKa7Fx7kee4PEiioCVD5t+EvdMfN+QFnV4iRtykkbzxcsXQ/sYTRhSYFEuXSaiGiwYgRBtZhquoYJ1n2HAfNxrICuIZ2QkkHfvuiq/FZSxVgbyGyIARnTdEOyUENDoqLqLP00X8c1WfNlWLtG3GPcdzKsNfJqMG3hDEbATERhT5+JKPHuUQKkZxrDzDescNdiE2iKzHG6kzTR2SfHRrhJuPwgv2JIqv5IyJUNC2WmR0SgyIlNEyPQo1sykpCs0HNcuoWXucM2hrKVvbY1iiQ60iaZLNoN33wzy+UgeJyYQVbhSRB4o9ymMuMuDyf2iB1hnK2NERwzf1h2sqTS72vFtvoU3oMtHPmhmPnKFkg9zpQAFfSH1M6/zfGh1HvUA1CmHMcFsecWga40UajWDYotuaGfk7XsgT1tBBewLE9b7Fg7fVJwYWghjnSVrZks45PHZRrZ4UeI5jCiq2BFDHlXrxTrnaw30TCIeLiZOW1cTaDTQMZmZ7d/svGrauCxpLiFkjuVYfB52KwyP+9FfWa5ziaMKR3HghIAm5A/MAHuDXeFyPMAzN0g41TCsW9IFNbySWJOU5laAimcqFUA5GY1sdy5Wr2lnbsCQ2wQeRWjVrLHWhb2csKNGJMzL79NqeYifjbStScrPArdporGptb2DHuoQ+MgoP6GwueQljCYryXpxGRV4nCL80D5zSii340KISwrIobVXmtUOnOPl3Aoh5RKPof7VWutNHiKE+lQ/GtEUWVY77at9iZ57EG3vr0+e+CquoW/UaYE+66b2aAPS7leWve7YVQX4ArJ4iMLEzpgnAymu78UIGNfH/kyMxC1ee6P+BgVgFI7LgcTpy6Kw/iZEStEWtjYBHb3xKJ0WgZ8OpkqZKzLk4kBAZ293Z3v8C"
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Resume
