import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

section SrFrameKG
/-! # Tree search: keygen short frame (`CODE_KG_ms_search`), skipping zeroing loops on already-zero memory -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

theorem searchAt_kg : SearchAt keygenImage KG_B_ms_search := by
  have h := CodeAt.sub codeAt_KG_ms_search 11 307 (by decide +kernel)
  rw [show (CODE_KG_ms_search.drop 11).take 307 = (CODE_ms_search.drop 39).take 307 from by decide +kernel] at h
  apply SearchAt.of_body
  rw [show ad KG_B_ms_search 39 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 11) from by decide]
  exact h

end ShrincsGolfCandidate.S2769.Machine.Sr

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEk := symRun { noAlias := true } ((CODE_KG_ms_search.drop 0).take 11) 0x1000#64 20
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 318).take 2) 0x1000#64 2

/-- The caller as the frame of keygen holds it: only `ra` is saved. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x8 => s.getMem (s.getReg .x2 + 18446744073709551480#64)
    | .x9 => s.getMem (s.getReg .x2 + 18446744073709551488#64)
    | .x18 => s.getMem (s.getReg .x2 + 18446744073709551496#64)
    | .x19 => s.getMem (s.getReg .x2 + 18446744073709551504#64)
    | .x20 => s.getMem (s.getReg .x2 + 18446744073709551512#64)
    | .x21 => s.getMem (s.getReg .x2 + 18446744073709551520#64)
    | .x22 => s.getMem (s.getReg .x2 + 18446744073709551528#64)
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x24 => s.getMem (s.getReg .x2 + 18446744073709551544#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | .x26 => s.getMem (s.getReg .x2 + 18446744073709551560#64)
    | .x27 => s.getMem (s.getReg .x2 + 18446744073709551568#64)
    | r => s.regs r }

theorem tXk (s : MachineState) (hpc : s.pc = ad KG_B_ms_search 346) (h0 : Ok (s.getReg .x2)) :
    ∃ t, Stp keygenImage KG_B_ms_search 2 348 [.x2, .x1] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧ t.getReg .x2 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 318 2 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligsSafe, kXk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kXk.res, E.eval]; first | rfl | decide

/-- `tL` from a `SearchAt` body (word 39). -/
theorem tLS {image : Image} {b : Word} (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kL rfl (hc.sub 39 3) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- **The entry in keygen**: 11 prologue steps + 3 `tL` steps = 14 steps straight to `m1_look` (word 48). -/
theorem frameIn_kg : FrameIn fkK PreKG keygenImage KG_B_ms_search KG_PC_ms_search := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have htbLo := hT.tbLo
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  have k8 : s.getReg .x2 + 18446744073709551480#64 = BitVec.ofNat 64 (T.F + 8) := spk P.sp (by omega) rfl (by decide)
  have k16 : s.getReg .x2 + 18446744073709551488#64 = BitVec.ofNat 64 (T.F + 16) := spk P.sp (by omega) rfl (by decide)
  have k24 : s.getReg .x2 + 18446744073709551496#64 = BitVec.ofNat 64 (T.F + 24) := spk P.sp (by omega) rfl (by decide)
  have k32 : s.getReg .x2 + 18446744073709551504#64 = BitVec.ofNat 64 (T.F + 32) := spk P.sp (by omega) rfl (by decide)
  have k40 : s.getReg .x2 + 18446744073709551512#64 = BitVec.ofNat 64 (T.F + 40) := spk P.sp (by omega) rfl (by decide)
  have k48 : s.getReg .x2 + 18446744073709551520#64 = BitVec.ofNat 64 (T.F + 48) := spk P.sp (by omega) rfl (by decide)
  have k56 : s.getReg .x2 + 18446744073709551528#64 = BitVec.ofNat 64 (T.F + 56) := spk P.sp (by omega) rfl (by decide)
  have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
  have k72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (T.F + 72) := spk P.sp (by omega) rfl (by decide)
  have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
  have k88 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (T.F + 88) := spk P.sp (by omega) rfl (by decide)
  have k96 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (T.F + 96) := spk P.sp (by omega) rfl (by decide)
  have k104 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (T.F + 104) := spk P.sp (by omega) rfl (by decide)
  have hspTb : s.getReg .x2 = BitVec.ofNat 64 T.tb := by rw [P.sp, P.tbEq]
  have htb : T.tb = T.F + 144 := P.tbEq
  have hne : ∀ x y, x ≤ 144 → y ≤ 144 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) :=
    fun x y _ _ h => ne' (by omega) (by omega) (by omega)
  have hst1 := symRun_safe_reloc kEk rfl (CodeAt.sub codeAt_KG_ms_search 0 11 (by decide +kernel)) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, kEk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]
    simp only [P.sp, ad8]
    repeat' apply And.intro
    all_goals first
      | exact ok (by omega) (by omega)
      | exact hne _ _ (by decide) (by decide) (by decide)
      | exact ne' (by omega) (by omega) (by omega))
  set u := kEk.res.st.toState s (kEk.res.pc.eval s + (KG_PC_ms_search + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hu
  have upc : u.pc = ad KG_B_ms_search 39 := by rw [hu, SymState.toState_pc]; dsimp only [kEk.res, E.eval]; decide
  have h1 : Stp keygenImage KG_B_ms_search 11 39 [.x2, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23] s u :=
    ⟨hst1, upc, SymState.regsPreserved rfl s _⟩
  have mu : ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then BitVec.ofNat 64 T.tb else if a = BitVec.ofNat 64 (T.F + 0) then s.getReg .x1 else s.getMem a := fun a => by
    rw [hu, SymState.toState_getMem]; simp only [kEk.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]; rw [hspTb]
  have ou1 : MemEqOutside [(T.F, T.F + 112)] s u := out_of (ws := [T.F + 0, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      rw [mu, if_neg hx.2, if_neg hx.1]) (by simp; omega)
  obtain ⟨t, h2, g8, g24, m2⟩ := tLS searchAt_kg u upc
  have run := h1.trans h2 (.x2 :: allClob)
  have ou' : MemEqOutside [(T.F, T.F + 112)] s t := fun a ha => (m2 a).trans (ou1 a ha)
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := fun a ha => ou' a (fun r hr => ha r (by simp_all))
  have u2 : u.getReg .x2 = BitVec.ofNat 64 T.F := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, k0, Nat.add_zero]
  have u9 : u.getReg .x9 = BitVec.ofNat 64 T.tb := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, hspTb]
  have u18 : u.getReg .x18 = T.x2 := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.x2_0]
  have u19 : u.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.s6]
  have u22 : u.getReg .x22 = 0x110000#64 := by rw [hu, SymState.toState_getReg]; rfl
  have u20 : u.getReg .x20 = BitVec.ofNat 64 T.tip0 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hspTb, ← P.w0.1]; exact P.tab 0 (by omega) 0 (by decide)
  have u21 : u.getReg .x21 = BitVec.ofNat 64 T.R := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.1]; exact P.tab 0 (by omega) 1 (by decide)
  have u23 : u.getReg .x23 = if T.few then 127#64 else 0#64 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.2]; exact P.tab 0 (by omega) 2 (by decide)
  have sv : Sav T (fkK s) t := by
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m2, mu, if_pos rfl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show t.getMem _ = s.getReg .x1; rw [m2, mu, if_neg (hne 0 104 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551480#64); rw [m2, mu, if_neg (hne 8 104 (by decide) (by decide) (by decide)), if_neg (hne 8 0 (by decide) (by decide) (by decide)), k8]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551488#64); rw [m2, mu, if_neg (hne 16 104 (by decide) (by decide) (by decide)), if_neg (hne 16 0 (by decide) (by decide) (by decide)), k16]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551496#64); rw [m2, mu, if_neg (hne 24 104 (by decide) (by decide) (by decide)), if_neg (hne 24 0 (by decide) (by decide) (by decide)), k24]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551504#64); rw [m2, mu, if_neg (hne 32 104 (by decide) (by decide) (by decide)), if_neg (hne 32 0 (by decide) (by decide) (by decide)), k32]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551512#64); rw [m2, mu, if_neg (hne 40 104 (by decide) (by decide) (by decide)), if_neg (hne 40 0 (by decide) (by decide) (by decide)), k40]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551520#64); rw [m2, mu, if_neg (hne 48 104 (by decide) (by decide) (by decide)), if_neg (hne 48 0 (by decide) (by decide) (by decide)), k48]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551528#64); rw [m2, mu, if_neg (hne 56 104 (by decide) (by decide) (by decide)), if_neg (hne 56 0 (by decide) (by decide) (by decide)), k56]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64); rw [m2, mu, if_neg (hne 64 104 (by decide) (by decide) (by decide)), if_neg (hne 64 0 (by decide) (by decide) (by decide)), k64]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551544#64); rw [m2, mu, if_neg (hne 72 104 (by decide) (by decide) (by decide)), if_neg (hne 72 0 (by decide) (by decide) (by decide)), k72]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64); rw [m2, mu, if_neg (hne 80 104 (by decide) (by decide) (by decide)), if_neg (hne 80 0 (by decide) (by decide) (by decide)), k80]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551560#64); rw [m2, mu, if_neg (hne 88 104 (by decide) (by decide) (by decide)), if_neg (hne 88 0 (by decide) (by decide) (by decide)), k88]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551568#64); rw [m2, mu, if_neg (hne 96 104 (by decide) (by decide) (by decide)), if_neg (hne 96 0 (by decide) (by decide) (by decide)), k96]
  refine ⟨t, 14, by decide, run, ?_, g8, (h2.keep .x9).trans u9, by rw [g24, u22]; rfl, sv,
    P.z1.out ou' (by omega) (by simp; omega),
    fun a h1 h2 h3 => P.z2.out ou' (by omega) (by simp; omega) a h1 (lt_of_lt_of_le h2 (clearBound T)) h3, oo⟩
  refine ⟨(h2.keep .x2).trans u2, (h2.keep .x18).trans u18, (h2.keep .x19).trans u19,
    (h2.keep .x20).trans u20, (h2.keep .x21).trans u21, (h2.keep .x22).trans u22, (h2.keep .x23).trans u23,
    fun d hd k hk => (out_at ou' (by omega) (by simp; omega)).trans (P.tab d hd k hk),
    P.inp.frame hT (fun a lo up => out_at ou' (by omega) (by simp; omega))⟩

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1] := by decide

/-- **The exit in keygen**: 3 steps. The caller gets back `sp` and `ra` only. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 3 := fun T s u hT hs S hu g hpc => by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have s0 : u.getMem (u.getReg .x2) = s.getReg .x1 := by
    have h := S.2 (0, Reg.x1) (by simp)
    rw [hu]; exact h
  obtain ⟨v, st, e1, e2, m⟩ := tXk u hpc (by rw [hu]; exact ok (by omega) (by omega))
  refine ⟨_, st.run.trans (SafeSteps.of_ret codeAt_KG_ms_search 320 rfl v (st.pc.trans (by decide))), ?_, fun r hr => ?_, ?_, fun a => ?_⟩
  · exact congrArg (· &&& ~~~1#64) (e1.trans s0)
  · rw [MachineState.getReg_setPC]
    by_cases hk : r ∈ [Reg.x2, .x1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [e2, hu, hs]; exact ad8 _ _
      · exact absurd (by decide) hr
    · rw [st.regs r hk]
      exact g r fun h => (clob_splitK r h).elim hr hk
  · rw [MachineState.getReg_setPC]; exact st.regs .x10 (by decide)
  · rw [MachineState.getMem_setPC]; exact m a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
end SrFrameKG

section E1SrAll

/-! # Search tables, query words and return contracts (PR 898, VM-safe, with abstract entry/exit frames)

`ms_core` is 898's end-to-end statement over a `WalkAt` site, with the entry and exit as `FrameIn` / `FrameOut`
hypotheses (keygen: the short frame above; sign: the native entry of `emuSignImage`, `SgSearchFrame`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_L3_HEAP ADDR_HT_HEAP)
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

theorem hard_le {T : Tab} : ∀ (t : Tr) (i : Nat), 263 * t.hardAt ≤ wW T t i
  | .tip r, i => by
    simp only [Tr.hardAt, wW, cEnt, wTip, tailC]
    by_cases h : r ≤ 3
    · omega
    by_cases four : r = 4
    · subst r; rw [show Nat.clog 2 4 = 2 by decide]; omega
    have hc : 3 ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (show 5 ≤ r by omega)
    have := Nat.mul_le_mul_right (16 * r + 21) hc
    omega
  | .join _ n l r, i => by
    have h1 := hard_le (T := T) l (2 * i)
    have h2 := hard_le (T := T) r (2 * i + 1)
    simp only [Tr.hardAt, wW, cEnt, cHlf, wJoin, tailC]
    by_cases h : n ≤ 2
    · omega
    have hc : 3 ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (show 5 ≤ 2 * n by omega)
    have := Nat.mul_le_mul_right (16 * (2 * n) + 21) hc
    omega

/-- End-to-end return and cost (898), from the entry frame `hEn` to the exit frame `hLv`. -/
theorem ms_core {image : Image} {b : Word} {T : Tab} {δ cL : Nat} (hc : WalkAt image b T δ)
    (rate : cL ≤ 263) (lazyRun : LazyTop image b cL 280) (batchRun : BatchTop image b cL (wT cL))
    {en : Word} {q allow : Nat} {fk : MachineState → MachineState} {P0 : Tab → MachineState → Prop} {cl : List Reg}
    (hEn : FrameIn fk P0 image b en allow) (hLv : FrameOut fk cl image b q) (hq : q ≤ allow)
    {s : MachineState} {c : Ctx} {t : Tr} {H cyc : Nat}
    (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T)
    (h4 : 4 ≤ T.tip0) (f : Fits T c t 1 H 0) (P : P0 T s) (hsp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144))
    (hhi : T.F + 144 ≤ T.tb) (hcl : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T) (fl : T.w 0 3 = 0#64)
    (hpc : s.pc = en) (room : cIn + 280 + wAll cL t + twC T (2 * T.tip0 - 2) 2 +
      (74 + 4 * δ) * T.tip0 + frC t ≤ cyc) :
    SafeSimRun image s (searchP c t H) (cyc + t.hard) (fun u r cst =>
      Ret s u cl [(0x1000, 0x1060), (T.hp + 64, T.hp + 64 * T.tip0),
        (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost cst cyc t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u (BitVec.ofNat 64 T.hp) t p) := by
  cases t with
  | tip r => have := f.1; omega
  | join β n tl tr =>
    have e := wAll_eq hT cL f
    have w1 : ∀ (t : Tr) i, cL * t.hardAt ≤ wT cL T t i :=
      fun t i => (Nat.mul_le_mul_right _ rate).trans ((hard_le t i).trans (Nat.le_add_right _ _))
    have top := SafeSimRun.inv ((top_spec plain hc hEn hLv hq lazyRun batchRun
      small hT hL h4 f (w1 tl 2) (w1 tr 3) P hsp hhi hcl fl hpc).run
      (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1)
      (fit_search c plain (.join β n tl tr) H)
    have le : topC δ T 280 (wT cL) (.join β n tl tr) ≤ cyc := by
      rw [topC,e]
      simp only [cIn,Nat.add_mul,Nat.mul_assoc] at room ⊢
      omega
    simp only [Tr.hard]
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ =>
      ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have hF := hT.F
      have h : (s.getReg .x2).toNat = T.F + 144 := by
        rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold MEMORY_BYTES at hF; omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)] ++
        [(T.hp + 64, T.hp + 64 * T.tip0)] ++ [(T.F, T.F + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and,
        forall_eq, exists_eq_or_imp, exists_eq_left, stk, MS_STATE, MS_TAB_END]
      omega
    · cases y with
      | none => exact h5
      | some p => exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

theorem room3 :
    cIn + 280 + wAll 260 (tabTr 3) + twN 3 + 74 * tip0 3 + frC (tabTr 3) + 1532861 ≤ msCyc 3 := by
  decide +kernel

theorem room3sign :
    cIn + 280 + wAll 263 (tabTr 3) + twN 3 + 86 * tip0 3 + frC (tabTr 3) + 1450000 ≤ msCyc 3 := by
  decide +kernel

theorem ht_pre {l tree : Nat} {s : MachineState} {tab heap : Word} {nds : List (List Node)}
    (hl : l < 4) (tabAt : MsTabAt s tab l) (align : tab.toNat % 8 = 0)
    (lo : (s.getReg .x2).toNat ≤ tab.toNat) (up : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES)
    (hh : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (ends : EndsAt s l nds)
    (sp : StackMS s 144) (a0 : s.getReg .x10 = tab) (a1 : s.getReg .x11 = heap)
    (a2 : s.getReg .x12 = BitVec.ofNat 64 tree) :
    let T := msT l ((s.getReg .x2).toNat - 144) tab.toNat heap.toNat (BitVec.ofNat 64 tree) (htInputs nds)
    TabOK T ∧ Pre T s := by
  have hk : l < 7 := by omega
  have lim : tip0 l ≤ 1024 := (heads_ok l hk).2.1
  have mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have sf := sp
  unfold StackMS at sf
  have tab' : BitVec.ofNat 64 tab.toNat = tab := by simp
  have hp' : BitVec.ofNat 64 heap.toNat = heap := by simp
  have th := (ht_rows l hl).1
  dsimp only
  constructor
  · apply msT_ok hk (by omega) (by omega)
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> refine ⟨trivial, ?_⟩ <;> omega
    · rcases hh with rfl | rfl <;> simp only [ADDR_L3_HEAP, ADDR_HT_HEAP, BitVec.toNat_ofNat] <;> omega
  · refine ⟨?_, a0.trans tab'.symm, a1.trans hp'.symm, a2, msT_w hk (by change MsTabAt s (BitVec.ofNat 64 tab.toNat) l; rwa [tab']), ?_,
      msT_head hk, ?_, ?_⟩
    · change _ = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144 + 144)
      rw [Nat.sub_add_cancel (by omega)]; simp
    · intro _ lf h j hj
      change lf < tip0 l at h
      exact ends.mem lf (by omega) j hj
    · change (s.getReg .x2).toNat - 144 + 144 ≤ tab.toNat
      omega
    · intro i hi
      have u := (msT_layout hk).lb i hi
      unfold clearHi
      change _ ≤ if tip0 l = 412 then _ else _
      rw [clear_end hk]
      exact u.2.2.2

/-! ### Sign site (any image with the sign search at `sgB`: the native search of `emuSignImage`) -/

theorem ms_spec_sign_of {image : Image} (hs : SrAtSign image sgB) {allow q : Nat}
    (hEn : FrameIn id Pre image sgB (ad sgB 0) allow) (hLv : FrameOut id callerClob image sgB q) (hq : q ≤ allow) :
    MsSpec3 image sgB := by
  intro s tree nds tab heap pc hw ht ha hlo hup hh ends sp a0 a1 a2
  obtain ⟨ok,pre⟩ := ht_pre (by decide : 3 < 4) ht ha hlo hup hh ends sp a0 a1 a2
  have run := ms_core (hs.walk (by rfl)) (cL := 263) le_rfl (lazyTopSign hs)
    (batchHT (Or.inr hs.search) (tip_sign hs) (join_sign hs) (by decide)) hEn hLv hq
    (c := htCtx 3 tree nds) (cyc := msCyc 3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) ok (msT_lim (by decide)) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) pre pre.sp pre.hi pre.cleared (by rfl) (pc.trans (BitVec.add_zero _).symm)
  specialize run (by
    change cIn + 280 + wAll 263 (htShape 3) +
      twC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 86 * tip0 3 + frC (htShape 3) ≤ msCyc 3
    rw [twC_eq]
    exact (Nat.le_add_right _ _).trans room3sign)
  have he : BitVec.ofNat 64 heap.toNat = heap := by simp
  simpa only [msT, he] using! (SafeSimRun.toSimRun run)

/-! ### Keygen site (short frame: `KG_ms_search`) -/

/-- The keygen search routines (keygen port `ImgKeygen`, 09:10). -/
theorem srAt_keygen : SrAt keygenImage KG_B_ms_search :=
  ⟨⟨codeAt_KG_ms_go, codeAt_KG_ms_base, codeAt_KG_ms_kids,
    by rw [if_neg (by decide)]; exact codeAt_KG_ms_htip, Or.inr rfl,
    by rw [if_neg (by decide)]; exact codeAt_KG_ms_fix,
    by rw [if_neg (by decide), if_neg (by decide)]; exact codeAt_KG_tip_pad,
    by rw [if_neg (by decide), if_neg (by decide)]; exact codeAt_KG_ms_f,
    codeAt_KG_ms_append, codeAt_KG_ms_link, codeAt_KG_ms_mark,
    Or.inl (by rw [← code_twins]; exact CodeAt.sub codeAt_KG_ms_twins 6 72 (by decide)),
    codeAt_KG_ms_pair, codeAt_KG_ms_next_pair, codeAt_KG_ms_read, Or.inl codeAt_KG_hout_nodem, codeAt_KG_hash_merge_m⟩,
    searchAt_kg, codeAt_KG_ms_hjoin,
    by have h := CodeAt.sub codeAt_KG_ms_twins 0 6 (by decide); rw [Nat.mul_zero, BitVec.add_zero] at h; exact h⟩

theorem join_keygen : BatchJoinHash keygenImage KG_B_ms_search :=
  fun {_} => Z.hjoin_spec srAt_keygen

theorem tip_keygen : BatchTipHash keygenImage KG_B_ms_search :=
  fun {_} => Z.htip_spec srAt_keygen

theorem ms_spec_keygen_safe_of (hc : SrAt keygenImage KG_B_ms_search)
    (lazyRun : LazyTop keygenImage KG_B_ms_search 260 280) (batchRun : BatchTop keygenImage KG_B_ms_search 260 (wT 260)) :
    MsSpecKGSafe keygenImage KG_PC_ms_search := by
  intro s nds tab heap hpc htab t8 hspTab t1 hh ends hst hs6 hz1 hz2
  have hk : (3 : Nat) < 7 := by decide
  have lim : tip0 3 ≤ 1024 := (heads_ok 3 hk).2.1
  have mem : MEMORY_BYTES = 2 ^ 24 := rfl
  have sf := hst
  unfold StackMS at sf
  set sp := (s.getReg .x2).toNat with hsp
  have hspEq : sp = tab.toNat := by rw [hsp, hspTab]
  have th := (ht_rows 3 (by decide)).1
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have hT : TabOK (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)) := by
    apply msT_ok hk (by omega) (by omega)
    · subst hh; simp only [ADDR_L3_HEAP, BitVec.toNat_ofNat]; refine ⟨trivial, ?_⟩; omega
    · subst hh; simp only [ADDR_L3_HEAP, BitVec.toNat_ofNat]; omega
  have P : PreKG (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)) s := {
    sp := by change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144); rw [Nat.sub_add_cancel (by omega), hsp]; simp
    tbEq := by change tab.toNat = sp - 144 + 144; omega
    s6 := hs6.trans eh.symm
    x2_0 := rfl
    tab := msT_w hk (by change MsTabAt s (BitVec.ofNat 64 tab.toNat) 3; rw [et]; exact htab)
    inp := fun _ lf h j hj => by
      change lf < tip0 3 at h
      exact ends.mem lf (by omega) j hj
    w0 := msT_head hk
    z1 := hz1
    z2 := hz2 }
  have hcl : ∀ i, (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)).Nd i →
      (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)).lb i + 8 * 2 ^ (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)).bt i ≤
        clearHi (msT 3 (sp - 144) tab.toNat heap.toNat 0#64 (htInputs nds)) := by
    intro i hi
    have u := (msT_layout hk).lb i hi
    unfold clearHi
    change _ ≤ if tip0 3 = 412 then _ else _
    rw [clear_end hk]
    exact u.2.2.2
  have run := ms_core (hc.walk _) (cL := 260) (by decide) lazyRun batchRun frameIn_kg frameOut_kg (by decide)
    (c := htCtx 3 0 nds) (cyc := msCyc 3) (fun _ _ _ => rfl)
    (by change tip0 3 ≤ 512; decide) hT (msT_lim hk) (by change 4 ≤ tip0 3; decide)
    (ht_fits (by decide) ends.size) P P.sp (by change sp - 144 + 144 ≤ tab.toNat; omega) hcl (by rfl) hpc
  specialize run (by
    change cIn + 280 + wAll 260 (htShape 3) +
      twC (msT 3 _ _ _ _ _) (2 * tip0 3 - 2) 2 + 74 * tip0 3 + frC (htShape 3) ≤ msCyc 3
    rw [twC_eq]
    exact (Nat.le_add_right _ _).trans room3)
  simpa only [msT, eh] using! run

/-- **Keygen**: the statement `KgNative` uses (NEEDS-SR.md §1). -/
theorem ms_spec_keygen_safe : MsSpecKGSafe keygenImage KG_PC_ms_search :=
  ms_spec_keygen_safe_of srAt_keygen (lazyTop srAt_keygen)
    (batch_of_hash srAt_keygen join_keygen tip_keygen (by decide))

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE

end E1SrAll
