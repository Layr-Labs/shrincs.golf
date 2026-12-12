import ShrincsGolfCandidate.Match.Machine.HtSignBase
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # `hs_path`: H0-LN HT entry (`haP 0`, 30 insns) and raw BGS entry (`haP 30`, 20 insns) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev haP (i : Nat) : Word := SG_PC_hs_path + BitVec.ofNat 64 (4 * i)
abbrev haC (i n : Nat) : List (BitVec 32) := (CODE_hs_path.drop i).take n

theorem ha_steps (i n : Nat) {r : Result} (h : symRun {} (haC i n) (haP i) 60 = some r) (hin : i + n ≤ CODE_hs_path.length) (s : MachineState)
    (hpc : s.pc = haP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_hs_path i n hin) s hpc ho

/-! ### Part 1: Raw BGS entry (`haP 30 .. haP 49`) -/

shrincs_block p0 := symRun {} (haC 30 7) (haP 30) 60
shrincs_block p1 := symRun {} (haC 37 12) (haP 37) 60
shrincs_block p2 := symRun {} (haC 49 1) (haP 49) 60

/-- Raw entry (`haP 30`): store the nonce from `H + 32 * n + 24` to `0x1a20 + 8 * l`. Works for `l < 5` (including BGS `l = 4`). -/
theorem p0_run {s : MachineState} {l n H : Nat} {v : Word} (hpc : s.pc = haP 30) (hl : l < 5) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h12 : s.getReg .x12 = BitVec.ofNat 64 n)
    (hv : s.getMem (BitVec.ofNat 64 (H + 32 * n + 24)) = v) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = haP 37 ∧ t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      RegsPreserved [.x5, .x7, .x28] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s t := by
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := n) (k := 5) (by decide) (by omega)
  have a0 : H + n * 2 ^ 5 + 24 = H + 32 * n + 24 := by omega
  have a1 : n * 2 ^ 5 + H + 24 = H + 32 * n + 24 := by omega
  have a2 : BitVec.ofNat 64 (8192 + l * 2 ^ 3 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  have a3 : BitVec.ofNat 64 (l * 2 ^ 3 + 8192 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  refine ⟨_, ha_steps 30 7 p0 (by decide) s hpc ?_, by simp only [Result.toState_pc, p0.res, E.eval]; decide, ?_,
    SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p0.res, h10, h11, h12, sh3, sh5, e3, e5, a0, a1, a2, a3, hv]
  · exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩
  · rw [if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  · rw [if_neg (ha _ (by omega) (by omega))]

/-- One path node (`haP 37`). The third word of a Merkle node is 0. -/
theorem p1_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = haP 37) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ 2 ^ 24)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) (hk : InMerkle nd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if n / 2 = 1 then haP 49 else haP 37) ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, _⟩ := hm
  simp only [bv_ofNat_add] at m0 m1
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have hs := ha_steps 37 12 p1 (by decide) s hpc (by
    ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  refine ⟨_, hs, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [p1.res, h12, h11, h6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0, m1, S2769.Machine.merkle_hiBit_zero hk, bne_iff_ne]
  · by_cases h : n / 2 = 1
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (a := D) (b := D + 16) (by omega) (by omega) (by omega)), if_neg (ofNat_ne (a := D) (b := D + 8) (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (a := D + 8) (b := D + 16) (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- Raw return via `jr t4` (`haP 49`). -/
theorem p2_run {s : MachineState} (hpc : s.pc = haP 49) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, ha_steps 49 1 p2 (by decide) s hpc (by simp [Result.obligs, p2.res, Oblig.all]),
    by ev [p2.res]; rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem copy_run {H e N : Nat} {o : List Node} (hH8 : H % 8 = 0) (hHlo : 0x40000 ≤ H) (hH : H ≤ 0x100000) (he : e < 2048) (hN : e / 2 ^ N = 1) (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) :
    ∀ (r j D : Nat) (s : MachineState), j + (r + 1) = N → D % 8 = 0 → D + 32 * (r + 1) ≤ 0x4000 → s.pc = haP 37 →
      (∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) → s.getReg .x12 = BitVec.ofNat 64 (e / 2 ^ j) → s.getReg .x11 = BitVec.ofNat 64 H →
      s.getReg .x6 = BitVec.ofNat 64 D →
    ∃ t, Steps signImage s (12 * (r + 1)) (12 * (r + 1)) t ∧ t.pc = haP 49 ∧ (∀ i < r + 1, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD (j + i) 0)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32 * (r + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 32 * (r + 1))] s t := by
  have hmk : ∀ i < N, InMerkle (o.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hk _ (List.getElem_mem _)
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  intro r
  induction r with
  | zero =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, _, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show j + 1 = N by omega, if_pos hN] at p
    refine ⟨t, st, p, fun i hi => ?_, v6, r1, m1.mono fun a ha => by rngat ha; rng; omega⟩
    obtain rfl : i = 0 := by omega
    exact nd
  | succ r ih =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6
    obtain ⟨t, st, p, nd, v12, v6, r1, m1⟩ := p1_run hpc (hle j) hH8 hH hD8 (by omega) h12 h11 h6 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at p v12
    have h3 : e / 2 ^ (j + 1) ≠ 1 := fun h => by
      have h4 : e / 2 ^ N = e / 2 ^ (j + 1) / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      rw [h, hN, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h4; omega
    rw [if_neg h3] at p
    obtain ⟨t', st', p', nd', v6', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p
      (fun i hi => node_frame m1 (hn i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega)) v12 ((r1 _ (by decide)).trans h11) v6
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', fun i hi => ?_, by rw [v6']; congr 1; ring, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- Raw `hs_path` entry (`haP 30`): stores nonce to `0x1a20 + 8 * l`, copies `N ≥ 1` path nodes to `D`, returns via `jr t4`. Used by `bgs_sign`. -/
theorem pathRaw_run {s : MachineState} {l H D e N : Nat} {o : List Node} {v : Word} (hl : l < 5) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hDlo : 0x30a0 ≤ D) (hD8 : D % 8 = 0) (hN0 : 1 ≤ N) (hD : D + 32 * N ≤ 0x4000) (he : e < 2048) (hN : e / 2 ^ N = 1)
    (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) (hpc : s.pc = haP 30)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H) (x12 : s.getReg .x12 = BitVec.ofNat 64 e)
    (x6 : s.getReg .x6 = BitVec.ofNat 64 D) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * e + 24)) = v)
    (hsib : ∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) :
    ∃ t, Steps signImage s (8 + 12 * N) (8 + 12 * N) t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      (∀ i < N, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD i 0)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧ t.getReg .x6 = BitVec.ofNat 64 (D + 32 * N) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (D, D + 32 * N)] s t := by
  obtain ⟨r, hr⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  obtain ⟨t1, s1, p1, w1, r1, m1⟩ := p0_run hpc hl he hH8 hH x10 x11 x12 hv
  obtain ⟨t2, s2, p2, nd, w6, r2, m2⟩ := copy_run hH8 (by omega) hH he hN hk hlen r 0 D t1 (by omega) hD8 (by omega) p1
    (fun i hi => node_frame m1 (hsib i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
    (by rw [pow_zero, Nat.div_one]; exact (r1 _ (by decide)).trans x12) ((r1 _ (by decide)).trans x11) ((r1 _ (by decide)).trans x6)
  have R12 : RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t2 := r1.trans r2 (by decide) (by decide)
  obtain ⟨t3, s3, p3, r3, m3⟩ := p2_run p2
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), by rw [p3, R12 _ (by decide)],
    fun i hi => by
      have := nd i (by omega)
      rw [Nat.zero_add] at this
      exact node_frame (rs := []) (fun a _ => m3 a) this (by omega) (by simp),
    by rw [m3, fr m2 (by omega) (by rng; omega), w1],
    by rw [r3 _ (by simp), w6, hr],
    R12.trans r3 (fun _ h => h) (by decide),
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m3, m2 a (by rng; omega), m1 a (by rng; omega)]⟩

/-! ### Part 2: H0-LN HT entry (`haP 0 .. haP 29`) -/

shrincs_block ph0a := symRun {} (haC 0 7) (haP 0) 60
shrincs_block ph0b := symRun {} (haC 7 8) (haP 7) 60
shrincs_block phChk := symRun {} (haC 15 1) (haP 15) 60
shrincs_block phStep := symRun {} (haC 16 11) (haP 16) 60
shrincs_block phDone := symRun {} (haC 27 3) (haP 27) 60

/-- HT prologue (`haP 0..14`): store nonce to `0x1a20 + 8*l`, load `auth0` into `(x14, x15)`, set `x12 = e/2`, `x6 = D`, `x29 = 1`. -/
theorem ph0_run {s : MachineState} {l H D e : Nat} {a0 : Node} {v : Word} (hpc : s.pc = haP 0) (hl : l < 4) (he : e < 2048)
    (hH8 : H % 8 = 0) (hHlo : 0x40000 ≤ H) (hH : H ≤ 0x100000)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H) (x12 : s.getReg .x12 = BitVec.ofNat 64 e)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 D) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * e + 24)) = v)
    (ha0 : NodeAt s (BitVec.ofNat 64 (H + 32 * (e ^^^ 1))) a0) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = haP 15 ∧ t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      t.getReg .x14 = nodeLo0 a0 ∧ t.getReg .x15 = nodeLo1 a0 ∧ t.getReg .x12 = BitVec.ofNat 64 (e / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 D ∧ t.getReg .x29 = 1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x14, .x15, .x28, .x29] s t ∧ MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s t := by
  have hx : e ^^^ 1 < 2048 := xor1_lt (k := 11) he (by decide)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := e) (k := 5) (by decide) (by omega)
  have e5x := shlN (a := e ^^^ 1) (k := 5) (by decide) (by omega)
  have e1 : BitVec.ofNat 64 e >>> 1 = BitVec.ofNat 64 (e / 2) := bv_shr_ofNat_eq e 1 (by omega)
  have a0_eq : H + e * 2 ^ 5 + 24 = H + 32 * e + 24 := by omega
  have a1_eq : e * 2 ^ 5 + H + 24 = H + 32 * e + 24 := by omega
  have ax0 : H + (e ^^^ 1) * 2 ^ 5 = H + 32 * (e ^^^ 1) := by omega
  have ax1 : (e ^^^ 1) * 2 ^ 5 + H = H + 32 * (e ^^^ 1) := by omega
  have a2 : BitVec.ofNat 64 (8192 + l * 2 ^ 3 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  have a3 : BitVec.ofNat 64 (l * 2 ^ 3 + 8192 + 18446744073709550112) = BitVec.ofNat 64 (0x1a20 + 8 * l) := by interval_cases l <;> decide
  -- First 7 insns: store nonce
  have sa := ha_steps 0 7 ph0a (by decide) s hpc (by
    ev [ph0a.res, x10, x11, x12, sh3, sh5, e3, e5, a0_eq, a1_eq, a2, a3]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u := ph0a.res.toState s
  have pu : u.pc = haP 7 := by dsimp only [u]; ev [ph0a.res]
  have ra : RegsPreserved [.x5, .x7, .x28] s u := SymState.regsPreserved rfl s _
  have ma : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8)] s u := memOne (by omega) fun a ha => by
    dsimp only [u]; ev [ph0a.res, x10, x11, x12, sh3, sh5, e3, e5, a0_eq, a1_eq, a2, a3]
    rw [if_neg (ha _ (by omega) (by omega))]
  have wu : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v := by
    dsimp only [u]; ev [ph0a.res, x10, x11, x12, sh3, sh5, e3, e5, a0_eq, a1_eq, a2, a3, hv]
    rw [if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  have ha0u := node_frame ma ha0 (by omega) (by rng; omega)
  obtain ⟨m0, m1, _⟩ := ha0u
  simp only [bv_ofNat_add] at m0 m1
  have u11 : u.getReg .x11 = BitVec.ofNat 64 H := (ra _ (by decide)).trans x11
  have u12 : u.getReg .x12 = BitVec.ofNat 64 e := (ra _ (by decide)).trans x12
  have u13 : u.getReg .x13 = BitVec.ofNat 64 D := (ra _ (by decide)).trans x13
  -- Next 8 insns: load auth0 + init loop regs
  have sb := ha_steps 7 8 ph0b (by decide) u pu (by
    ev [ph0b.res, u11, u12, u13, sh5, e5x, xor1N (show e < 2 ^ 16 by omega), ax0, ax1]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set t := ph0b.res.toState u
  have rb : RegsPreserved [.x5, .x6, .x12, .x14, .x15, .x29] u t := SymState.regsPreserved rfl u _
  have mb : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  refine ⟨t, (sa.trans sb).of_eq (by decide) (by decide), by dsimp only [t]; ev [ph0b.res], (mb _).trans wu, ?_, ?_, ?_, ?_, rfl,
    ra.trans rb (by decide) (by decide), fun a ha => (mb a).trans (ma a ha)⟩
  all_goals dsimp only [t]; ev [ph0b.res, u11, u12, u13, sh1, sh5, e1, e5x, xor1N (show e < 2 ^ 16 by omega), ax0, ax1, m0, m1]

/-- One HT climb step (`haP 15..26`) when `n ≠ 1`. -/
theorem phStep_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = haP 15) (hn : n < 2048) (hn1 : n ≠ 1)
    (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ 2 ^ 24)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 n) (h11 : s.getReg .x11 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D)
    (h29 : s.getReg .x29 = 1#64) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) (hk : InMerkle nd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = haP 15 ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x12 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have s0 := ha_steps 15 1 phChk (by decide) s hpc trivial
  have p0 : (phChk.res.toState s).pc = haP 16 := by
    ev [phChk.res, h12, h29]
    rw [if_neg (by rw [beq_iff_eq]; exact ofNat_ne (by omega) (by decide) hn1)]
  have r0 : RegsPreserved [] s (phChk.res.toState s) := SymState.regsPreserved rfl s _
  have m0e : ∀ a, (phChk.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  set u := phChk.res.toState s
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, _⟩ := hm
  simp only [bv_ofNat_add] at m0 m1
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have u12 : u.getReg .x12 = BitVec.ofNat 64 n := (r0 _ (by simp)).trans h12
  have u11 : u.getReg .x11 = BitVec.ofNat 64 H := (r0 _ (by simp)).trans h11
  have u6 : u.getReg .x6 = BitVec.ofNat 64 D := (r0 _ (by simp)).trans h6
  have s1 := ha_steps 16 11 phStep (by decide) u p0 (by
    ev [phStep.res, u12, u11, u6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  clear_value u
  refine ⟨_, (s0.trans s1).of_eq (by decide) (by decide), by simp only [Result.toState_pc, phStep.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, ?_, ?_,
    r0.trans (SymState.regsPreserved rfl u _) (by decide) (fun _ h => h),
    fun a ha => (memOne (s := u) (lo := D) (hi := D + 24) (by omega) (fun b hb => by
      ev [phStep.res, u12, u11, u6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
      rw [if_neg (hb _ (by omega) (by omega)), if_neg (hb _ (by omega) (by omega)), if_neg (hb _ (by omega) (by omega))]) a ha).trans (m0e a)⟩
  all_goals ev [phStep.res, u12, u11, u6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0e, m0, m1, S2769.Machine.merkle_hiBit_zero hk]
  · rw [if_neg (ofNat_ne (a := D) (b := D + 16) (by omega) (by omega) (by omega)), if_neg (ofNat_ne (a := D) (b := D + 8) (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (a := D + 8) (b := D + 16) (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial

/-- HT climb loop for `N` upper siblings (`e / 2 ^ N = 1`). -/
theorem phLoop_run {H e N : Nat} {o : List Node} (hH8 : H % 8 = 0) (hHlo : 0x40000 ≤ H) (hH : H ≤ 0x100000) (he : e < 2048) (hN : e / 2 ^ N = 1)
    (hk : ∀ x ∈ o, InMerkle x) (hlen : o.length = N) :
    ∀ (r j D : Nat) (s : MachineState), j + r = N → D % 8 = 0 → D + 32 * r ≤ 0x4000 → s.pc = haP 15 →
      (∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * (e / 2 ^ i ^^^ 1))) (o.getD i 0)) →
      s.getReg .x12 = BitVec.ofNat 64 (e / 2 ^ j) → s.getReg .x11 = BitVec.ofNat 64 H → s.getReg .x6 = BitVec.ofNat 64 D → s.getReg .x29 = 1#64 →
    ∃ t, Steps signImage s (12 * r) (12 * r) t ∧ t.pc = haP 15 ∧ t.getReg .x12 = 1#64 ∧
      (∀ i < r, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (o.getD (j + i) 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x28] s t ∧ MemEqOutside [(D, D + 32 * r)] s t := by
  have hmk : ∀ i < N, InMerkle (o.getD i 0) := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hk _ (List.getElem_mem _)
  have hle : ∀ j, e / 2 ^ j < 2048 := fun j => (Nat.div_le_self _ _).trans_lt he
  intro r
  induction r with
  | zero =>
    intro j D s hj _ _ hpc _ h12 _ _ _
    obtain rfl : j = N := by omega
    rw [hN] at h12
    exact ⟨s, Steps.refl _, hpc, h12, fun _ h => absurd h (by omega), fun _ _ => rfl, fun _ _ => rfl⟩
  | succ r ih =>
    intro j D s hj hD8 hD hpc hn h12 h11 h6 h29
    have hne1 : e / 2 ^ j ≠ 1 := fun h => by
      have h4 : e / 2 ^ N = e / 2 ^ j / 2 ^ (r + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
      rw [h, hN, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h4; omega
    obtain ⟨t, st, p, nd, v12, v6, r1, m1⟩ := phStep_run hpc (hle j) hne1 hH8 hH hD8 (by omega) h12 h11 h6 h29 (hn j (by omega)) (hmk j (by omega))
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at v12
    obtain ⟨t', st', p', v12', nd', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p
      (fun i hi => node_frame m1 (hn i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
      v12 ((r1 _ (by decide)).trans h11) v6 ((r1 _ (by decide)).trans h29)
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', v12', fun i hi => ?_, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · rngat ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- **HT `hs_path` (`SG_PC_hs_path`)**: stores leaf nonce to `0x1a20 + 8*l`, returns `auth0` in `(x10, x11)`, writes `N` upper siblings to `D`. -/
theorem pathHT_run {s : MachineState} {l H D e N : Nat} {a0 : Node} {hiSibs : List Node} {v : Word}
    (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x40000 ≤ H) (hH : H ≤ 0x100000)
    (hDlo : 0x30a0 ≤ D) (hD8 : D % 8 = 0) (hD : D + 32 * N ≤ 0x4000) (he : e < 2048) (hN : e / 2 ^ (N + 1) = 1)
    (hk : ∀ x ∈ hiSibs, InMerkle x) (hlen : hiSibs.length = N) (hpc : s.pc = SG_PC_hs_path)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 l) (x11 : s.getReg .x11 = BitVec.ofNat 64 H) (x12 : s.getReg .x12 = BitVec.ofNat 64 e)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 D) (hv : s.getMem (BitVec.ofNat 64 (H + 32 * e + 24)) = v)
    (ha0 : NodeAt s (BitVec.ofNat 64 (H + 32 * (e ^^^ 1))) a0)
    (hsib : ∀ i < N, NodeAt s (BitVec.ofNat 64 (H + 32 * ((e / 2) / 2 ^ i ^^^ 1))) (hiSibs.getD i 0)) :
    ∃ t, Steps signImage s (19 + 12 * N) (19 + 12 * N) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 a0 ∧ t.getReg .x11 = nodeLo1 a0 ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * l)) = v ∧
      (∀ i < N, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) (hiSibs.getD i 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t ∧
      MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (D, D + 32 * N)] s t := by
  have he2 : e / 2 < 2048 := (Nat.div_le_self _ _).trans_lt he
  have hN2 : (e / 2) / 2 ^ N = 1 := by rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hN
  have hle : ∀ i, (e / 2) / 2 ^ i < 2048 := fun i => (Nat.div_le_self _ _).trans_lt he2
  obtain ⟨t1, s1, p1, w1, v14, v15, v12, v6, v29, r1, m1⟩ := ph0_run (hpc.trans (by decide)) hl he hH8 hHlo hH x10 x11 x12 x13 hv ha0
  obtain ⟨t2, s2, p2, w12, nd, r2, m2⟩ := phLoop_run hH8 hHlo hH he2 hN2 hk hlen N 0 D t1 (by omega) hD8 (by omega) p1
    (fun i hi => node_frame m1 (hsib i hi) (by have := xor1_lt (k := 11) (hle i) (by decide); omega) (by rng; omega))
    (by rw [pow_zero, Nat.div_one]; exact v12) ((r1 _ (by decide)).trans x11) v6 v29
  have s3 := ha_steps 15 1 phChk (by decide) t2 p2 trivial
  set t3 := phChk.res.toState t2
  have p3 : t3.pc = haP 27 := by
    dsimp only [t3]; ev [phChk.res, w12, (r2 _ (by decide)).trans v29]; decide
  have r3 : RegsPreserved [] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have s4 := ha_steps 27 3 phDone (by decide) t3 p3 trivial
  set t4 := phDone.res.toState t3
  have r4 : RegsPreserved [.x10, .x11] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have R12 : RegsPreserved [.x5, .x6, .x7, .x12, .x14, .x15, .x28, .x29] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have R14 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x29] s t4 :=
    (R12.trans r3 (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  refine ⟨t4, (((s1.trans s2).trans s3).trans s4).of_eq (by simp only [phChk.res, phDone.res]; omega) (by simp only [phChk.res, phDone.res]; omega), ?_, ?_, ?_, ?_, fun i hi => ?_, R14, fun a ha => ?_⟩
  · dsimp only [t4]; ev [phDone.res, (r3 .x1 (by simp)).trans (R12 .x1 (by decide))]; rfl
  · dsimp only [t4]; ev [phDone.res, (r3 .x14 (by simp)).trans ((r2 .x14 (by decide)).trans v14)]
  · dsimp only [t4]; ev [phDone.res, (r3 .x15 (by simp)).trans ((r2 .x15 (by decide)).trans v15)]
  · rw [m4, m3, fr m2 (by omega) (by rng; omega), w1]
  · have := nd i hi; rw [Nat.zero_add] at this
    exact node_frame (rs := []) (fun a _ => (m4 a).trans (m3 a)) this (by omega) (by simp)
  · rngat ha
    rw [m4, m3, m2 a (by rng; omega), m1 a (by rng; omega)]

end ShrincsGolfCandidate.S2769.Machine.HtS
