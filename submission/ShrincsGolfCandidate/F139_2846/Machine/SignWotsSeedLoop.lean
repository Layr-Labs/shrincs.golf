import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedPairStep
import ShrincsGolfCandidate.F139_2846.Machine.WotsSeedIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev clobbers : List Reg := SignWotsSeedPairStep.clobbers

abbrev frame (p : Word) (n : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + 24 * n)]

def PairAt (s : MachineState) (p : Word) (second : Prop) (a : BitVec 256) : Prop :=
  SlotAt s p (seedNodeCFromPair a 0) ∧
  (second → SlotAt s (p + 24#64) (seedNodeCFromPair a 1))

structure Args (s : MachineState) (seed : Node) (l : Fin 4) (lf j len : Nat)
    (tree base : Word) : Prop where
  query : SignWotsSeedQuery.Args s seed l lf j tree
  layout : SignWotsSeedStore.Layout s
  ptr : s.getReg .x14 = base
  lenReg : s.getReg .x13 = BitVec.ofNat 64 len

theorem address_toNat (p : Word) (d : Nat) (h : p.toNat + d ≤ MEMORY_BYTES) :
    (p + BitVec.ofNat 64 d).toNat = p.toNat + d := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at *
  omega

theorem slotAt_of_mem {s t : MachineState} {p : Word} {x : NodeC}
    (keep : ∀ k : Fin 3, t.getMem (p + BitVec.ofNat 64 (8 * k.val)) =
      s.getMem (p + BitVec.ofNat 64 (8 * k.val)))
    (hx : SlotAt s p x) : SlotAt t p x := by
  have h0 := keep 0
  change t.getMem (p + (0 : Word)) = s.getMem (p + (0 : Word)) at h0
  rw [show p + (0 : Word) = p from BitVec.add_zero p] at h0
  exact ⟨h0.trans hx.1, (keep 1).trans hx.2.1, (keep 2).trans hx.2.2⟩

private theorem seed_kept {s t : MachineState} {p : Word} {n : Nat}
    (hp : 0x1320 ≤ p.toNat) (hm : MemEqOutside (frame p n) s t)
    (a : Word) (ha : a.toNat < 0x1000) : t.getMem a = s.getMem a := by
  apply hm
  intro r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> left <;> simp only [Prod.fst] <;> omega

shrincs_block advanceBlock := symRun {} sign_block_3588 0x3588#64 2

private theorem advance (s : MachineState) (j len : Nat) (hj : j < 12)
    (hlen : len ≤ 24) (hpc : s.pc = 0x3588#64)
    (hi : s.getReg .x29 = BitVec.ofNat 64 (2 * j + 1))
    (hl : s.getReg .x13 = BitVec.ofNat 64 len) :
    ∃ t, Steps signImage s 2 2 t ∧
      t.pc = (if 2 * (j + 1) < len then 0x34cc#64 else 0x3590#64) ∧
      t.getReg .x29 = BitVec.ofNat 64 (2 * (j + 1)) ∧
      RegsPreserved [.x29] s t ∧ t.mem = s.mem := by
  let t := advanceBlock.res.toState s
  have hidx : BinOp.eval (.w .add) (BitVec.ofNat 64 (2 * j + 1)) 1#64 =
      BitVec.ofNat 64 (2 * (j + 1)) := by interval_cases j <;> decide
  have hlt : BitVec.ofNat 64 (2 * (j + 1)) < BitVec.ofNat 64 len ↔ 2 * (j + 1) < len := by
    change (BitVec.ofNat 64 _).toNat < (BitVec.ofNat 64 _).toNat ↔ _
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have ho : advanceBlock.res.obligs s := by simp [Result.obligs, advanceBlock.res, Oblig.all]
  refine ⟨t, symRun_sound advanceBlock codeAt_sign_block_3588 s hpc ho, ?_, ?_,
    SymState.regsPreserved (st := advanceBlock.res.st) rfl s _, rfl⟩
  · have hb : (BitVec.ofNat 64 (2 * (j + 1))).ult (BitVec.ofNat 64 len) = true ↔
        2 * (j + 1) < len := by
      change decide (BitVec.ofNat 64 (2 * (j + 1)) < BitVec.ofNat 64 len) = true ↔ _
      rw [decide_eq_true_eq, hlt]
    simp [t, advanceBlock.res, E.eval, CmpOp.eval, hi, hl, hidx, hb]
  · change BinOp.eval (.w .add) (s.getReg .x29) 1#64 = _
    rw [hi, hidx]

theorem step (s : MachineState) (seed : Node) (l : Fin 4) (lf j len : Nat)
    (tree base p : Word) (hj : j < 12) (hlen : len ≤ 24)
    (hp : SlotValid p) (hhi : p.toNat + 48 ≤ MEMORY_BYTES)
    (hAddr : base + BitVec.ofNat 64 (48 * j) = p)
    (hpc : s.pc = 0x34cc#64) (h : Args s seed l lf j len tree base) :
    SimRun signImage s (qQuery (reqPrfWotsPair l.val lf j tree seed)) 49
      (fun t ans c =>
        t.pc = (if 2 * (j + 1) < len then 0x34cc#64 else 0x3590#64) ∧
        PairAt t p (2 * j + 1 < len) ans ∧ Args t seed l lf (j + 1) len tree base ∧
        RegsPreserved clobbers s t ∧ MemEqOutside (frame p (if 2 * j + 1 < len then 2 else 1)) s t ∧
        c.cycles ≤ 184 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  refine (SignWotsSeedPairStep.step s seed l lf j tree base (BitVec.ofNat 64 len) p
    hj hp hhi hAddr h.ptr h.lenReg hpc h.query h.layout).then_steps_var (M := 2) ?_
  rintro u a c hu _
  obtain ⟨t, hut, htPc, htIndex, htReg, htMem⟩ :=
    advance u j len hj hlen hu.pc hu.index ((hu.regs .x13 (by decide)).trans h.lenReg)
  have hRegs := hu.regs.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
  have hlt : BitVec.ofNat 64 (2 * j + 1) < BitVec.ofNat 64 len ↔ 2 * j + 1 < len := by
    change (BitVec.ofNat 64 _).toNat < (BitVec.ofNat 64 _).toNat ↔ _
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hMem : MemEqOutside (frame p (if 2 * j + 1 < len then 2 else 1)) s t := by
    intro w hw
    rw [MachineState.getMem, htMem, ← MachineState.getMem]
    apply hu.mem
    intro r hr
    simp only [SignWotsSeedPairStep.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hw _ (by simp)
    · exact hw _ (by simp)
    · have hOut := hw (p.toNat, p.toNat + 24 * (if 2 * j + 1 < len then 2 else 1)) (by simp)
      simp only [Prod.fst, Prod.snd] at hOut ⊢
      have hb : (decide (BitVec.ofNat 64 (2 * j + 1) < BitVec.ofNat 64 len) : Bool) =
          decide (2 * j + 1 < len) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact hlt
      rw [hb]
      by_cases hh : 2 * j + 1 < len <;> simpa only [hh, decide_true, decide_false, if_true,
        if_false, Bool.false_eq_true, Nat.mul_one] using hOut
  refine ⟨2, 2, t, le_rfl, hut, htPc, ⟨?_, ?_⟩, ?_, hRegs, hMem, ?_⟩
  · simpa only [SlotAt, MachineState.getMem, htMem] using hu.first
  · intro hn
    have hh := hu.next (decide_eq_true (hlt.mpr hn))
    simpa only [SlotAt, MachineState.getMem, htMem] using hh
  · exact ⟨⟨(hRegs .x6 (by decide)).trans h.query.queryPtr,
      (hRegs .x12 (by decide)).trans h.query.answerPtr,
      (hRegs .x7 (by decide)).trans h.query.base, htIndex,
      (hRegs .x28 (by decide)).trans h.query.factor,
      (hRegs .x15 (by decide)).trans h.query.treeWord,
      (seed_kept hp.1 hMem _ (by decide)).trans h.query.seedLow,
      (seed_kept hp.1 hMem _ (by decide)).trans h.query.seedHigh⟩,
      ⟨(hRegs .x6 (by decide)).trans h.layout.queryPtr,
        (hRegs .x16 (by decide)).trans h.layout.digitMask,
        (hRegs .x17 (by decide)).trans h.layout.lowMask⟩,
      (hRegs .x14 (by decide)).trans h.ptr, (hRegs .x13 (by decide)).trans h.lenReg⟩
  · rw [hu.charge]
    split <;> decide

private theorem add_pair (p : Word) (i : Nat) :
    p + 48#64 + BitVec.ofNat 64 (48 * i) = p + BitVec.ofNat 64 (48 * (i + 1)) := by
  rw [BitVec.add_assoc, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add]
  exact congrArg (fun n => p + BitVec.ofNat 64 n) (by omega)

theorem loop (seed : Node) (l : Fin 4) (lf len : Nat) (tree base : Word)
    (n j : Nat) (s : MachineState)
    (hCount : j + n = (len + 1) / 2) (hLen : len ≤ 24)
    (hLow : 0x1320 ≤ (base + BitVec.ofNat 64 (48 * j)).toNat)
    (hAlign : (base + BitVec.ofNat 64 (48 * j)).toNat % 8 = 0)
    (hHigh : (base + BitVec.ofNat 64 (48 * j)).toNat + 48 * n ≤ MEMORY_BYTES)
    (hpc : s.pc = (if n = 0 then 0x3590#64 else 0x34cc#64))
    (h : Args s seed l lf j len tree base) :
    let p := base + BitVec.ofNat 64 (48 * j)
    SimRun signImage s (WotsSeedIdeal.pairs seed l lf tree n j) (49 * n)
      (fun t pairs c => t.pc = 0x3590#64 ∧
        (∀ i : Fin n, PairAt t (p + BitVec.ofNat 64 (48 * i.val))
          (2 * (j + i.val) + 1 < len) (pairs i)) ∧
        RegsPreserved clobbers s t ∧ MemEqOutside (frame p (len - 2 * j)) s t ∧
        c.cycles ≤ 184 * n ∧ c.blocks = n ∧ c.calls = n) := by
  dsimp only
  induction n generalizing j s with
  | zero =>
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, fun i => Fin.elim0 i, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by decide, rfl, rfl⟩
  | succ n ih =>
    let p := base + BitVec.ofNat 64 (48 * j)
    let p' := base + BitVec.ofNat 64 (48 * (j + 1))
    change 0x1320 ≤ p.toNat at hLow
    change p.toNat % 8 = 0 at hAlign
    change p.toNat + 48 * (n + 1) ≤ MEMORY_BYTES at hHigh
    have hNext : p + 48#64 = p' := by
      change (base + BitVec.ofNat 64 (48 * j)) + 48#64 = _
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (48 * j)) 48#64, ← BitVec.add_assoc]
      exact add_pair base j
    have hNat : p'.toNat = p.toNat + 48 := by
      rw [← hNext]
      exact address_toNat p 48 (by omega)
    have hstep := step s seed l lf j len tree base p (by omega) hLen ⟨hLow, hAlign, by omega⟩
      (by omega) rfl (by simpa using hpc) h
    let prepend (a : BitVec 256) (rest : Fin n → BitVec 256) : Fin (n + 1) → BitVec 256 :=
      Fin.cons a rest
    let tail (a : BitVec 256) := prepend a <$> WotsSeedIdeal.pairs seed l lf tree n (j + 1)
    have hrun := hstep.bind (ideal₂ := tail) (m₂ := 49 * n) (by
      rintro u a c ⟨huPc, _, huArgs, _, _, _⟩ _
      apply SimRun.map
      exact ih (j + 1) u (by omega) (by rw [show (base + BitVec.ofNat 64 (48 * (j + 1))) = p' from rfl, hNat]; omega)
        (by rw [show (base + BitVec.ofNat 64 (48 * (j + 1))) = p' from rfl, hNat]; omega)
        (by rw [show (base + BitVec.ofNat 64 (48 * (j + 1))) = p' from rfl, hNat]; omega)
        (by rw [huPc]; by_cases hn : n = 0
            · rw [if_pos hn, if_neg (by omega)]
            · rw [if_neg hn, if_pos (by omega)]) huArgs)
    change SimRun signImage s (WotsSeedIdeal.pairs seed l lf tree (n + 1) j) _ _
    rw [show WotsSeedIdeal.pairs seed l lf tree (n + 1) j =
      (qQuery (reqPrfWotsPair l.val lf j tree seed) >>= tail) by
        simp only [WotsSeedIdeal.pairs, tail, prepend, map_eq_bind_pure_comp, Function.comp_def]]
    refine hrun.conseq (by omega) ?_
    rintro t pairs c ⟨u, a, c₁, c₂, ⟨_, huAt, _, huReg, huMem, hc₁, hb₁, ha₁⟩, _,
      ⟨rest, ⟨htPc, htAt, htReg, htMem, hc₂, hb₂, ha₂⟩, rfl⟩, _, rfl⟩ _
    refine ⟨htPc, ?_, huReg.trans htReg (fun _ x => x) (fun _ x => x), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero, Nat.add_zero, prepend, Fin.cons_zero]
        have keep (d : Nat) (hd : d < 48) :
            t.getMem (p + BitVec.ofNat 64 d) = u.getMem (p + BitVec.ofNat 64 d) := by
          apply htMem
          rw [address_toNat p d (by omega)]
          intro r hr
          simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; simp only [Prod.snd]; omega
          · right; simp only [Prod.snd]; omega
          · left; change p.toNat + d < p'.toNat; omega
        exact ⟨slotAt_of_mem (fun k => keep _ (by have := k.isLt; omega)) huAt.1, fun hs =>
          slotAt_of_mem (fun k => by
            rw [BitVec.add_assoc, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
            exact keep _ (by have := k.isLt; omega)) (huAt.2 hs)⟩
      · simp only [Fin.val_succ, prepend, Fin.cons_succ]
        rw [← add_pair p k.val, hNext, show j + (k.val + 1) = j + 1 + k.val by omega]
        exact htAt k
    · intro a ha
      have hreq := ha (0x1000, 0x1040) (by simp [frame])
      have hans := ha (0x1180, 0x11a0) (by simp [frame])
      have harr := ha (p.toNat, p.toNat + 24 * (len - 2 * j)) (by simp [frame, p])
      refine (htMem a ?_).trans (huMem a ?_)
      · intro r hr
        simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hreq
        · exact hans
        · change a.toNat < p'.toNat ∨ p'.toNat + 24 * (len - 2 * (j + 1)) ≤ a.toNat
          simp only [Prod.fst, Prod.snd] at harr
          omega
      · intro r hr
        simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hreq
        · exact hans
        · simp only [Prod.fst, Prod.snd] at harr ⊢
          by_cases hh : 2 * j + 1 < len <;> simp [hh] <;> omega
    · change c₁.cycles + c₂.cycles ≤ 184 * (n + 1)
      omega
    · change c₁.blocks + c₂.blocks = n + 1
      omega
    · change c₁.calls + c₂.calls = n + 1
      omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop
