-- Modified 2026-12-19 (Yukon, CL-c: exact per-role chain budgets in the merged chain loop, proof only; ours): save_run/advance/chain_spec bounded by the role's save cost
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): chain head, inline walk exit, save/close paths certified per chain
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-16. Use counted verifier chain, pair and table cursors.
-- Modified 2026-12-16. Share verifier pair saves using the x17 pair pointer.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share verifier chain header and pointer setup across both schedules.
-- Modified 2026-12-16 by ty-perbole. Share indexed verifier-chain loads.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.SmMerge
import ShrincsGolfCandidate.Match.Machine.HtVer

namespace ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : PairedVerify.Item} {p : ParsedSig} {authTop : Nat}

def siblings (r : S54F.Row) (v : S54F.Table) (c st : Nat) : List Node :=
  if c < r.plain then [] else
    let pair := r.pair v (r.ix c st)
    [pair.1,pair.2]

def sourceAt (r : S54F.Row) (c st : Nat) : Nat :=
  if c < r.plain then 0x1000 else pairA (r.ix c st) + 8

theorem sourceBounds (r : S54F.Row) (c st : Nat) :
    sourceAt r c st % 8 = 0 ∧ sourceAt r c st + 64 ≤ 0x38d0 := by
  unfold sourceAt
  split
  · decide
  next h =>
    have := (r.earlier (c := c) (by omega) (r.top c - 1 - st)).1
    have := r.shape.1
    unfold pairA S54F.Row.ix
    omega

def Clean (l : Fin 4) (c : Nat) (a : Word) : Prop :=
  (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) ∧
  ∀ st, let src := sourceAt (row91 l) c st
        a.toNat ≠ src ∧ a.toNat ≠ src+16 ∧ a.toNat ≠ src+24

def WalkFrame (l : Fin 4) (c : Nat) (s t : MachineState) : Prop :=
  RegsPreserved (.x23 :: walkRegs) s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

/-- Yukon CL: a chain's head also advances the digit and node cursors x20/x21. -/
def ChainFrame (l : Fin 4) (c : Nat) (s t : MachineState) : Prop :=
  RegsPreserved (.x20 :: .x21 :: .x23 :: walkRegs) s t ∧ ∀ a, Clean l c a → t.getMem a = s.getMem a

proof_archive 19371 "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"
variable {r : S54F.Row} {u t : MachineState} {c tree i : Nat} {w : Nat → Node} {v : S54F.Table}

/-! ### Yukon CL (idea: RKursatV, submission 0ba8e4cd): one merged chain loop.
Fold words (F10H/B7 indices): 76 `addi x1,x0,2`, 77 `addi x15,x15,40`; loop head 78: `x17 = x23; x23 += x31`,
three node loads at x21, `x21 += 32`, the digit at x20, `x20 += 8`, `beq x16,x0,S`; header 87..96, entry 97..99,
walk 100..122 (falls into S); save S = 123..131 (slot stores, `x15 += 16`, `x1 = x1>>1 | x30<<42`, `x14 += 1`,
`x6 = x1 & 7`, `beq x6,x0,C`), 132 `bne x23,x22,L`, 133..134 lone chain (`x15 += 16; x1 >>= 1`); close C = 135
`beq x15,x12,F`, 136 `sd x1,-72(x15)`, 137 `addi x6,x0,18`, 138 `bltu x14,x6,76`; 139..141 roots (`x15 = x26-24`,
`x1 = 4`, `j 77`); F = 142 `or x15,x1,x24`, then the leaf words at 143. -/

abbrev loadRegs : List Reg := [.x10,.x16,.x17,.x20,.x21,.x23,.x28,.x29,.x30]

structure SetupRegs (l : Fin 4) (c : Nat) (s : MachineState) : Prop where
  idx : s.getReg .x14 = BitVec.ofNat 64 c
  tab : s.getReg .x17 = BitVec.ofNat 64 (cursor23 l c)
  next : s.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1))
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x1260 + 8*(c+1))
  x21 : s.getReg .x21 = BitVec.ofNat 64 (slotA (1 + htChainOff l) + 32*(c+1))

shrincs_block chainE := symRun {} (foldPiece 63 2) (foldPC 63) 2
shrincs_block nodeLoad := symRun {} (foldPiece 65 7) (foldPC 65) 7

theorem validDigit (l : Fin 4) {ds : List Nat} (ok : PairedVerify.WotsOK l ds)
    {c : Nat} (hc : c < (row91 l).size) :
    ds.getD c 0 ≤ (row91 l).top c ∧ (row91 l).top c < 54 := by
  have d := ((paired_word l ds).mp ok).2.1 c hc
  have width := (htL_le _ l.isLt).2.2.1
  change ds.getD c 0 < (row91 l).width c at d
  unfold S54F.Row.top
  refine ⟨by omega,?_⟩
  unfold S54F.Row.width
  change htW l - _ - 1 < 54
  omega

theorem chain_load (V : Env s0 gd p authTop) (l : Fin 4)
    {tree lf c : Nat} {s : MachineState} {ds : List Nat} {v : S54F.Table}
    (ok : PairedVerify.WotsOK l ds) (hc : c < (row91 l).size) (h : ChainAt s0 l tree lf ds c v s) :
    ∃ t, Steps verifyImage s 9 9 t ∧
      t.pc = (if ds.getD c 0 = 0 then foldPC 108 else foldPC 72) ∧
      NodeRegs t .x28 .x29 .x30 (sent p l c) ∧ t.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) ∧
      RegsPreserved loadRegs s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ SetupRegs l c t := by
  have pc : s.pc = foldPC 63 := by rw [h.pc, chainIndex, if_pos hc]
  have st := piece_run chainE (by decide) s pc trivial
  let u := chainE.res.toState s
  have ru : RegsPreserved [.x17,.x23] s u := SymState.regsPreserved rfl _ _
  have u17 : u.getReg .x17 = BitVec.ofNat 64 (cursor23 l c) := h.loop.x23
  have u23 : u.getReg .x23 = BitVec.ofNat 64 (cursor23 l (c+1)) := by
    change s.getReg .x23 + s.getReg .x31 = _
    rw [h.loop.x23,h.loop.x31,bv_ofNat_add,cursor23_succ]
  have pu : u.pc = foldPC 65 := rfl
  have cL : c < htL l := hc.trans_eq (row91 l).shape.2.1
  have len := htL_le _ l.isLt
  have cnt := validDigit l ok hc
  have ix : 1+htChainOff l+c < 133 := by omega
  have src : u.getReg .x21 = BitVec.ofNat 64 (slotA (1+htChainOff l+c)) := by
    rw [ru .x21 (by decide),h.loop.x21]
    congr 1; unfold slotA; omega
  have addr : u.getReg .x20 = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) := by
    rw [ru .x20 (by decide),h.loop.x20,show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add]
  have node := V.node h.fr _ _ (V.sig.chains _ ix)
    (by unfold slotA Saf; omega) (by unfold slotA Saf; omega) (by unfold slotA Saf; omega)
  have dig := h.dig c cL
  have run := piece_run nodeLoad (by decide) u pu (by
    simp only [Result.obligs,nodeLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,BitVec.add_zero,src,addr,
      show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl,bv_ofNat_add,slotA]
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  let z := nodeLoad.res.toState u
  have rz : RegsPreserved [.x16,.x20,.x21,.x28,.x29,.x30] u z := SymState.regsPreserved rfl _ _
  have mu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have nd : NodeRegs z .x28 .x29 .x30 (sent p l c) := by
    refine ⟨?_,?_,?_⟩
    · change u.getMem (u.getReg .x21) = _
      rw [src,mu]; exact node.1
    · change u.getMem (u.getReg .x21 + BitVec.ofNat 64 8) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.1
    · change u.getMem (u.getReg .x21 + BitVec.ofNat 64 16) = _
      rw [src,bv_ofNat_add,mu]; exact node.2.2
  have d : z.getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    change u.getMem (u.getReg .x20) = _
    rw [addr,mu]; exact dig
  have pos : z.pc = (if ds.getD c 0 = 0 then foldPC 108 else foldPC 72) := by
    have eq : BitVec.ofNat 64 (ds.getD c 0) = 0#64 ↔ ds.getD c 0 = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    change (if (z.getReg .x16 == 0#64) = true then foldPC 108 else foldPC 72) = _
    simp only [d,beq_iff_eq,eq]
  have sz : Steps verifyImage s 9 9 z := st.trans run
  refine ⟨z,sz,pos,nd,d,ru.trans rz (by decide) (by decide),fun a => mu a,
    ⟨?_,(rz _ (by decide)).trans u17,(rz _ (by decide)).trans u23,?_,?_⟩⟩
  · rw [rz _ (by decide),ru _ (by decide)]; exact h.loop.x14
  · change u.getReg .x20 + 8#64 = _
    rw [ru .x20 (by decide),h.loop.x20,bv_ofNat_add] <;> exact congrArg _ (by omega)
  · change u.getReg .x21 + 32#64 = _
    rw [ru .x21 (by decide),h.loop.x21,bv_ofNat_add] <;> exact congrArg _ (by omega)

shrincs_block chainHeader := symRun {} (foldPiece 72 10) (foldPC 72) 10
shrincs_block chainEntry := symRun {} (foldPiece 82 3) (foldPC 82) 3

set_option maxHeartbeats 1600000 in
proof_archive 1832 "jVXLbtNAFN3nK67ExgYT2U6atGlSpCKQKlGoqEQXVbEce5xMNbFde+I2RUhIbMpXdIMEfAF7PiVfwpmx83BSUbLJZOae+zj33Js044UvGckxSzI2oZzJaerJJCVDUI9e85jaJhkBzm99idNYHQPqk+ua1GsQPodcfmBBM4lgQZ02bOQZCZOekbPbbne67bbdbXXtvZ0dp+PsPIHFc40jMnhExiY8MJtTIbfvDSNLrvcceG4GU5mbpko6JsNBQmdJFprERM7INmlQuf+HB1VhgAIGNJzBOuKxF/g5y0lQf/+AeCxZVviiugz0ZcgCHrJGI93gjMdcetLnYpOzeMHapwKnYz8Y85idSmA/6wyNVJFZNPE1oCgR4clL2nXXSV4lnPNbZpYo6Q81bMTkezai5o3TBX6r2GCa5UnmtlBSYFbQG6ezAe08AI1VCir5GCmUzazg7gbcVXD7xrFtG31dCGJ+95UkXVp0SfNv36mFix90KlmaU8EyHs2OJv6IUYH3SxiqV1kjwRgm4ewoDtmNTl5ZVC1F2PwkYzm6w0I6RwG2pQi4gLfSkzG/+0JXFjwiy2O05wp+i+WPdWdKfnWWU+Gje1pXco0ke73KMsr6c1fpSXHXJ/TmEJIhUYWgUpRyo1lpohWmqlNsL2SYMQiR0fz+p2e1LMG8LBJWylmA0zSmYIzsXsUym4GhWaVHE5WDOwlRcl9YCqFjn84mWmrNrEYZ3gHwrAj+PBocqAvrhTe//wXU2C8YMWTYg3yWweAhR4HaGxXmRil1HT4jo66ufh/8utUg6EoRcBHqGvdaX1onO+2SiK1prAavAuW3Kr3aYGi46/4XHKsFZovh8PBT6P02UEJTtCYTNvLNZbTpZGvYHivykWEEPn7qfnRXfUfnr+kc2rHgzRoWXj4WngZ77Aptcmv9XiWpTEszPwwv4Gg4qyovhdx7SN4w+/NbB+SRlyaV7UWZxlKAGO2lLCoqsiSZ1LgrgwhauC3LgH4ssLbKTc8GzorrVe5lQH2uZRSD1PWM1jwuA4MpwVTfVkxUE2Xh6V0U4W+shAdJPMrI2a8CNfzhMGOFXtlqlYChNzyXaq2oyrBPOlgnXWuxV1rlcmk0/gI="
set_option maxHeartbeats 1200000 in
proof_archive 11479 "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"
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
instance (l : Fin 4) (c : Nat) : Decidable (CertOK l c) := by
  unfold CertOK; infer_instance

section
set_option Elab.async false
set_option maxHeartbeats 1600000
proof_archive 1696 "rdNLCoMwEIDhfU8xS92ZFBTsY1MKhULddF/SOGBAq8Qg9Ai9R0/WkzTdCSmok+yGGOZDftJpNQiDYCpsNTYgUZtjApGEHC7CxBBVyo4StpDGdjjY78UZEnuS7+D+BPUwqAdR36Tosf9d3OyhRKlKXHX/lqfj5XVrxxQ+rzfIscV4GIxxR7NHLpcF4jKXy1yOsyBcMd2J0Zcv7+SBUTr5cDM7hfm763QnTl++vJMHRunkwxHeE507TXda05cv7+SBUTr5cIT3NI/7Ag=="
end

theorem certOK (l : Fin 4) {c : Nat} (hc : c < (row91 l).size) : CertOK l c := by
  fin_cases l
  · exact if x : c < 6 then certE0 c x else if y : c < 12 then certE6 c (by omega) y
      else if z : c < 17 then certE12 c (by omega) z else certE17 c (by omega) hc
  · exact if x : c < 6 then certO0 c x else if y : c < 12 then certO6 c (by omega) y
      else if z : c < 17 then certO12 c (by omega) z else certO17 c (by omega) hc
  · exact if x : c < 6 then certT0 c x else if y : c < 12 then certT6 c (by omega) y
      else if z : c < 17 then certT12 c (by omega) z else certT17 c (by omega) hc
  · exact if x : c < 6 then certH0 c x else if y : c < 12 then certH6 c (by omega) y
      else if z : c < 17 then certH12 c (by omega) z else certH17 c (by omega) hc

shrincs_block saveHead := symRun {} (foldPiece 108 9) (foldPC 108) 9
shrincs_block saveOpen := symRun {} (foldPiece 117 1) (foldPC 117) 1
shrincs_block saveLone := symRun {} (foldPiece 118 2) (foldPC 118) 2
shrincs_block closeTest := symRun {} (foldPiece 120 1) (foldPC 120) 1
shrincs_block closeStore := symRun {} (foldPiece 121 3) (foldPC 121) 3
shrincs_block blockOpen := symRun {} (foldPiece 61 2) (foldPC 61) 2
shrincs_block rootsOpen := symRun {} (foldPiece 124 3) (foldPC 124) 3
shrincs_block rootsSlot := symRun {} (foldPiece 62 1) (foldPC 62) 1
shrincs_block finOr := symRun {} (foldPiece 127 1) (foldPC 127) 1

abbrev saveRegs : List Reg := [.x1,.x6,.x14,.x15,.x30]

structure SaveOut (l : Fin 4) (lf c m b : Nat) (x : Node) (u z : MachineState) : Prop where
  mem : ∀ a : Word, a.toNat ≠ slotAddr (row91 l) c → a.toNat ≠ slotAddr (row91 l) c + 8 →
    (roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 → a.toNat ≠ pairA (pairIndex (row91 l) c)) →
    z.getMem a = u.getMem a
  low : lowAt z (slotAddr (row91 l) c) x
  bits : roleOf l c = 1 ∨ roleOf l c = 2 ∨ roleOf l c = 3 →
    z.getMem (BitVec.ofNat 64 (pairA (pairIndex (row91 l) c))) =
      BitVec.ofNat 64 (accN 2 2 (m + 2^(openLen (row91 l) c) * b))
  x14 : z.getReg .x14 = BitVec.ofNat 64 (c+1)
  x15 : c+1 < (row91 l).size → z.getReg .x15 = BitVec.ofNat 64 (slotAddr (row91 l) (c+1))
  x1 : c+1 < (row91 l).size → z.getReg .x1 = BitVec.ofNat 64 (accN (sent0 (row91 l) (c+1))
    (openLen (row91 l) (c+1)) (if roleOf l c = 0 then m + 2^(openLen (row91 l) c) * b else 0))
  fin : (row91 l).size ≤ c+1 → z.getReg .x15 =
    BitVec.ofNat 64 (accN 4 3 (m + 2^(openLen (row91 l) c) * b)) ||| baseHdr l lf
  pc : z.pc = foldPC (chainIndex l (c+1))

set_option maxHeartbeats 1600000 in
proof_archive 36557 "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"
end ShrincsGolfCandidate.S2769.Machine.Survive.HtVer

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv OracleComp
theorem bgsVerify_spec : Survive.VerifyTopP.BgsVerifySpec :=
  bgsVerify_of FtsVerP.mergeRun_survive
section
variable (HT : Survive.VerifyTopP.HtSpec) (PS : Survive.VerifyTopP.PairedPathSpec) {image : Program → Image}
include HT PS
proof_archive 635 "nZBNasMwEIX3PsUsrY0xAYfWkEUplGQVU4d0aRRnYgn/yGhkFfcGvUdP1pNUsd20hraQaiONZua9b8YIVBprsKjlqc9UmalTJgz4wkIMsuYFQjAmYQVpp620OH1szlkGsQfufKYSLjUe9+cCiXpbThrxyvuqabUqtmXirOBQ0H60phZzWO8gSUFYz8y58j6vkDIS3In/F9HfqTag7rC8hYr3qjPuMbSzYOTNuZGquR+8IIrCZRjOwec0V+CrutVI5NTpavqRXbjqNSfBwJdN2xkXbob7EY9BKl+Q3DRT32VgtLx6kkbcNfSM+qEBAf4fW9Bdc2EZTBgLvqPD++sbLBbRzc9bmQ/5224cw6DtfQA="
end
proof_archive 943 "fVNNS+RAEL3Pr6hjAhIGYWQdGEEiMuJhw0bUW2g7NXYzmXTo7sSdFcGT6NU/4GVhd/9WfomVTiZEx9kQyEe9evVe5cUKVBpXUKGWi3WiFglXdI9pUjC+xBS8EKYQl7qSFQZhaU/QcC0Lq7QPXhQPipeO4kIVURAxSRQRsyIukBPweoCbW0IGYTumq0fnW4DIzXf1EdBxL1fsFgkWaXWr2Qrqp1c4a949gCcqKrSAoLUCs56vfeGgPkwd2abUCnXKJervy46jfv7jYB65CUx5c3AIGVur0tKNQ/itW8mZlSoP1zxDA5PJ+GA87pvr50cSRrrmzAjyKPOitPR45q4/MA1i+QsNUXYK/T3XR2OxYtmVtOI4N3eoT3MQ4P1Hiy7z3rab4vsBV6tCozEkz0D98hv29yffYDqDmzVNEaxCELZ53qxC2PYDJnLBOFISIIRriM4JjT8Zt1C//d2kZNkEhdrppAiIam+TH+42kRjBmgjtAg2kfcLUb/9GtoskL21Ce5DprgA26hdkPaH1ZDA7+hSgTLEUU+poyj1rQaE0W7w7szvcUNMaZ8qSP6r0jP3ijMN/xTm3HdcItvfd/HOCyXxg+KMRV21nvgM="
variable {image : Program → Image}
proof_archive 626 "nZDBTsMwDIbvfQof20tVTeoElXZASIidQAyNYxVaD0drkyhOg8ob8B48GU9C1paKXhAjlyT279+f7Qi1xRY8WnnoS32EmDwUIFvxgpCOYdjArrNeepwC21M2gSKCcL5T90JarPcngUR7d5w8ik1QzfalPpTkgNx+jLDBCoxwxKUXjayBfOSWTFVfNcglkwj25+PFj9qk3D2vL6ERve5ceAzlSTqyVsJJra6HLpDn2TrLFtCL/v/h162xyBya8Bn4IzwF9a1gSiCWynQufLfD/YB1upNvyGGcqW6eGAPKk3R0pfgV7Y0CgviXNdhOzSxDkyRJF9Cf7x+wWuUXy7X8UPxhK4Fh8I6+AA=="
end ShrincsGolfCandidate.S2769.Machine
