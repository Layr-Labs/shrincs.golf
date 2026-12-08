import ShrincsGolfCandidate.M167_2832.SmallKeygen.Support
import ShrincsGolfCandidate.M167_2832.Machine.RvPath

/-!
# Compact PIS-2 Keygen Refinement Proof (`SmallKeygen/Refinement.lean`)

Proves exact lockstep RV64IM refinement of the 133-instruction (`532 B`) depth-first
PIS-2 key generator `compactImage` to `SmallKeygen.keygenIdeal` on every oracle:
- `keygen_execSim`
- `keygen_output`
- `keygen_termination`
-/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 200000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

private abbrev image : Image := compactImage
private def loaded (sk : SecretKey) : MachineState := initialState compactSubmission .keygen sk

/-! ### `Run` Combinator & Path Helpers -/

private structure Run {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (steps cycles : Nat)
    (Post : MachineState → α → Prop) : Prop where
  sim : SimRun image s p steps (fun t a c => Post t a ∧ c.cycles ≤ cycles)

private theorem Run.weaken {α : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P Q : MachineState → α → Prop} (r : Run s p k c P)
    (hk : k ≤ k') (hc : c ≤ c') (post : ∀ t a, P t a → Q t a) :
    Run s p k' c' Q :=
  ⟨r.sim.conseq hk fun t a _ h _ => ⟨post t a h.1, h.2.trans hc⟩⟩

private theorem Run.bind {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {q : α → OracleComp HashSpec β} {k c k' c' : Nat} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} (r : Run s p k c P)
    (next : ∀ t a, P t a → Run t (q a) k' c' Q) :
    Run s (p >>= q) (k + k') (c + c') Q := by
  refine ⟨(SimRun.bind r.sim (fun t a _ hp _ => (next t a hp.1).sim)).conseq le_rfl ?_⟩
  rintro t b _ ⟨u, a, cost, cost', ⟨_, hc⟩, _, ⟨hp, hc'⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add hc hc'⟩

private theorem Run.map {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {k c : Nat} {P : MachineState → α → Prop} (r : Run s p k c P) (f : α → β) :
    Run s (f <$> p) k c (fun t b => ∃ a, P t a ∧ b = f a) := by
  refine ⟨(SimRun.map f r.sim).conseq le_rfl ?_⟩
  rintro t b _ ⟨a, ⟨hp, hc⟩, rfl⟩ _
  exact ⟨⟨a, hp, rfl⟩, hc⟩

private theorem Run.pre {α : Type} {s t : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P : MachineState → α → Prop} (h : Steps image s k c t)
    (r : Run t p k' c' P) : Run s p (k + k') (c + c') P := by
  refine ⟨(SimRun.steps_then h r.sim).conseq le_rfl ?_⟩
  rintro u a _ ⟨cost, ⟨hp, hc⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add_left hc c⟩

private theorem Run.done {α : Type} {s t : MachineState} {k c : Nat}
    (a : α) (h : Steps image s k c t) : Run s (pure a) k c (fun u b => u = t ∧ b = a) := by
  refine ⟨(SimRun.of_steps_val a h).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨rfl, rfl⟩, le_rfl⟩

private theorem Run.hash {s : MachineState} {q : Query}
    (fetchCall : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0#64)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) :
    Run s (hQuery q) 1 (130 * q.blocks) (fun t a => t = writeHash s a) := by
  refine ⟨(SimRun.of_hash fetchCall service valid packet).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl⟩ _
  exact ⟨rfl, le_rfl⟩

private def pin (σ : SymState) (r : Reg) (v : Word) : SymState :=
  { σ with regs := σ.regs.set r (.c v) }

private theorem pin_entry {σ : SymState} {s : MachineState} {pc : Word} {r : Reg} {v : Word}
    (he : σ.toState s pc = s) (hr : s.getReg r = v) :
    (pin σ r v).toState s pc = s := by
  unfold pin
  rw [← SymState.toState_setReg, he]
  by_cases zero : r = .x0
  · subst r; rfl
  · rw [setReg_of_ne _ _ zero]
    apply MachineState.ext' <;> try rfl
    funext j
    by_cases h : j = r
    · subst j
      simp only [if_pos rfl]
      rw [← hr]
      cases r <;> simp_all [MachineState.getReg, E.eval]
    · simp [h]

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

private theorem path_steps {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).1

private theorem path_ecall {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (e : r.stop = .ecall) :
    fetch image (r.toState s) = some (.base .ECALL) :=
  (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).2.2 e

private theorem block_steps {image : Image} {cfg : Config} {start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    {code : List (BitVec 32)} (run : symRunAux cfg code start fuel σ = some r)
    (location : CodeAt image start code) (obl : r.obligs s)
    (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (symRunAux_sound cfg image s _ _ _ _ _ run location ((Oblig.all_iff s _).mp obl)).1

private theorem atPC (pc : Word) (i : Nat) (h : pc.toNat = 0x1000 + 4 * i) (hi : i ≤ 133) :
    CodeAt image pc (compactCode.drop i) := by
  have len : compactCode.length = 133 := rfl
  change _ ∧ _ ∧ _ ∧ compactCode.drop i <+: compactCode.drop _
  rw [h, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

/-! ### Symbolic Blocks for `compactCode` (133 instructions) -/

private def gp := pin SymState.init .x3 0x3000
private def response := pin SymState.init .x12 0x3200

shrincs_block setup           := pathRun {} image 0x1028 16 0x1000 SymState.init
shrincs_block finish          := pathRun {} image 0 12 0x1018 SymState.init
shrincs_block treeBranch      := symRunAux {} (compactCode.drop 10) 0x1028 1 SymState.init
shrincs_block left            := pathRun {} image 0x1028 8 0x102c SymState.init
shrincs_block right           := pathRun {} image 0x1028 8 0x103c SymState.init
shrincs_block merge           := pathRun {} image 0 32 0x104c gp
shrincs_block leafInit        := pathRun {} image 0x10a8 12 0x1090 gp
shrincs_block leafBranch      := symRunAux {} (compactCode.drop 42) 0x10a8 1 SymState.init
shrincs_block prf0Prep        := pathRun {} image 0 8 0x10ac gp
shrincs_block prf1Prep        := pathRun {} image 0 12 0x10b8 gp
shrincs_block prfDone         := pathRun {} image 0x10d4 8 0x10cc gp
shrincs_block chainHornerInit := pathRun {} image 0x10e0 8 0x10d4 gp
shrincs_block hornerInit      := pathRun {} image 0x10f0 8 0x10e0 SymState.init
shrincs_block gmCheck         := symRunAux {} (compactCode.drop 60) 0x10f0 2 SymState.init
shrincs_block gmXor           := pathRun {} image 0x1100 4 0x10f8 SymState.init
shrincs_block gmShift         := pathRun {} image 0x1124 16 0x1100 SymState.init
shrincs_block gmLoopBr        := symRunAux {} (compactCode.drop 73) 0x1124 1 SymState.init
shrincs_block hornerAdd       := pathRun {} image 0x1140 12 0x1128 gp
shrincs_block hornerBr        := symRunAux {} (compactCode.drop 80) 0x1140 1 SymState.init
shrincs_block rcInit          := pathRun {} image 0x1160 12 0x1144 gp
shrincs_block rcPrep          := pathRun {} image 0 12 0x1160 gp
shrincs_block rcReduce        := pathRun {} image 0x11ac 16 0x1180 response
shrincs_block rcBr            := symRunAux {} (compactCode.drop 107) 0x11ac 1 SymState.init
shrincs_block chainSave       := pathRun {} image 0x11d0 12 0x11b0 SymState.init
shrincs_block chainBr         := symRunAux {} (compactCode.drop 116) 0x11d0 1 SymState.init
shrincs_block activeLeafPrep  := pathRun {} image 0 8 0x11d4 SymState.init
shrincs_block padPrfPrep      := pathRun {} image 0 4 0x1204 SymState.init
shrincs_block padLeafPrep     := pathRun {} image 0 8 0x120c response
shrincs_block pack            := pathRun {} image 0x1200 12 0x11e4 response

private theorem pack_return (pc : Word) (h : pc.toNat % 4 = 0) :
    pc &&& ~~~1#64 = pc := by
  simpa using bv_add_align4 pc h 0

private theorem ret_step (s : MachineState) (pc : s.pc = 0x1200) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf := fetch_at_word (image := image) (idx := 128) rfl s pc (by decide)
  refine Steps.step hf ?_ (Steps.refl _)
  change ordinaryStep s (.base (.JALR .x0 .x1 0#12)) = _
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend12 0#12 = 0#64 by decide]

/-! ### Scratch Memory Regions & Persistent Environment -/

private abbrev scratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3040,0x3080),(0x3200,0x3220),(0x400,0x408),(0x410,0x570),
   (0x3600,0x3608),(0x3610,0x3630),(0x31f0,0x31f8),(0,8)]

private abbrev chainScratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220)]

private abbrev prfScratch : List (Nat × Nat) :=
  [(0,8),(0x3040,0x3080),(0x3200,0x3220)]

private theorem MemEqOutside.grow {s t : MachineState} {small big : List (Nat × Nat)}
    (h : MemEqOutside small s t) (sub : ∀ e ∈ small, ∃ f ∈ big, f.1 ≤ e.1 ∧ e.2 ≤ f.2) :
    MemEqOutside big s t :=
  fun addr hc => h addr fun e he => by
    obtain ⟨f, hf, h1, h2⟩ := sub e he
    rcases hc f hf with hlt | hge
    · left; omega
    · right; omega

private theorem regsWeaken {s t : MachineState} {a b : List Reg}
    (h : RegsPreserved a s t) (sub : ∀ r ∈ a, r ∈ b) : RegsPreserved b s t :=
  fun r hr => h r (fun ha => hr (sub r ha))

private theorem staticFrame (r : Result) (s : MachineState) (ranges : List (Nat × Nat))
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
      ranges.any (fun e => decide (e.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < e.2))) = true) :
    MemEqOutside ranges s (r.toState s) := by
  apply SymState.memEqOutside s (r.pc.eval s)
  intro kv hkv a ha neq
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h kv hkv)
  have hn : kv.1.base = none := Option.isNone_iff_eq_none.mp hb.1
  obtain ⟨e, he, hpos⟩ := List.any_eq_true.mp hb.2
  have hrange := of_decide_eq_true hpos
  have hout := ha e he
  rw [neq] at hout
  simp only [Addr.eval, hn] at hout
  omega

private theorem hashFrame (s : MachineState) (ans : BitVec 256) (addr : Nat)
    (hd : s.getReg .x12 = BitVec.ofNat 64 addr) (fit : addr + 32 < 2 ^ 64) :
    MemEqOutside [(addr, addr + 32)] s (writeHash s ans) := by
  apply writeHash_memEqOutside
  intro k hk a ha neq
  have ho := ha (addr, addr + 32) (by simp)
  have kn : k.toNat ≤ 24 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  rw [neq, hd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at ho
  omega

private def zeros : List Word :=
  [0x3008,0x3020,0x3028,0x3030,0x3038,0x408,0x570,0x578,0x3608,0x3630,0x3638,0x31f8,8,32,40,48,56] ++
    (List.range 42).map (fun i => BitVec.ofNat 64 (0x3220 + 8 * i))

private structure Env (s : MachineState) (seed : BitVec 128) : Prop where
  gp : s.getReg .x3 = 0x3000#64
  service : s.getReg .x5 = 0#64
  response : s.getReg .x12 = 0x3200#64
  requestLen : s.getReg .x11 = 64#64
  seed0 : s.getMem 16 = seed.extractLsb' 0 64
  seed1 : s.getMem 24 = seed.extractLsb' 64 64
  clean : ∀ a ∈ zeros, s.getMem a = 0#64

private theorem outsideZeros (a : Word) (ha : a ∈ zeros) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with h | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem Env.keep {s t : MachineState} {seed : BitVec 128} (env : Env s seed)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (dst : t.getReg .x12 = 0x3200#64) (len : t.getReg .x11 = 64#64) (m : MemEqOutside scratch s t) : Env t seed :=
  ⟨g.trans env.gp, svc.trans env.service, dst, len,
    (m 16 (by decide)).trans env.seed0, (m 24 (by decide)).trans env.seed1,
    fun a ha => (m a (outsideZeros a ha)).trans (env.clean a ha)⟩

private theorem gp_entry {s : MachineState} {seed : BitVec 128} {pc : Word}
    (env : Env s seed) (hp : s.pc = pc) : gp.toState s pc = s :=
  pin_entry (entry s hp) env.gp

private theorem wordUlt {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = _
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem ofNat64_ne {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000)
    (ne : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at h
  exact ne h

private theorem wordShl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-! ### Packet Header & Response Helpers -/

private abbrev leafHdr (leaf : Nat) : Word := (BitVec.ofNat 64 0x3000) ||| (BitVec.ofNat 64 leaf <<< 16)

private theorem prf0Hdr (leaf : Nat) (hl : leaf < 512) :
    leafHdr leaf ||| 1#64 = packHdr0 TAG_PRF 0 3 leaf 0 0 0 := by
  rw [BitVec.or_comm _ (1#64 : Word)]
  simpa only [leafHdr, BitVec.or_assoc, show (3#64 <<< 12 : Word) = 0x3000#64 by decide,
    show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 by decide, BitVec.or_zero] using
    packHdr0_prfHt 3 leaf 0 (by decide) (by omega) (by decide)

private theorem prf1Hdr (leaf : Nat) (hl : leaf < 512) :
    (leafHdr leaf ||| 1#64) ||| 0x10000000#64 = packHdr0 TAG_PRF 0 3 leaf 1 0 0 := by
  rw [BitVec.or_comm (leafHdr leaf) 1#64, BitVec.or_assoc, BitVec.or_comm (leafHdr leaf) 0x10000000#64]
  have h1 : (0x10000000#64 : Word) = BitVec.ofNat 64 1 <<< 28 := by decide
  rw [h1, BitVec.or_comm _ (leafHdr leaf)]
  simpa only [leafHdr, BitVec.or_assoc, show (3#64 <<< 12 : Word) = 0x3000#64 by decide] using
    packHdr0_prfHt 3 leaf 1 (by decide) (by omega) (by decide)

private theorem chainHdr (leaf ci : Nat) (hl : leaf < 512) (hc : ci < 22) :
    (BitVec.ofNat 64 ci <<< 28) ||| leafHdr leaf =
      packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 := by
  rw [BitVec.or_comm _ (leafHdr leaf)]
  unfold leafHdr
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  simp [packHdr0, TAG_CIRCUIT, KIND_F_HT, Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt (by omega : ci < 32)]

private theorem mergeHdr (idx h : Nat) (hi : idx < 512) (hh : h < 9) :
    (((BitVec.ofNat 64 idx <<< 16) ||| 0x3200#64) ||| (BitVec.ofNat 64 h <<< 28)) =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 idx h 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx <<< 16)]
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  simp [packHdr0, TAG_CIRCUIT, KIND_H_HT, Nat.mod_eq_of_lt (by omega : idx < 4096),
    Nat.mod_eq_of_lt (by omega : h < 32)]

private theorem merkle_hi_zero (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 :=
  merkle_hiBit_zero (inMerkle_merkleNodeOf a)

private def ResponseAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem 0x3200 = a.extractLsb' 0 64 ∧
  s.getMem 0x3208 = a.extractLsb' 64 64 ∧
  s.getMem 0x3210 = a.extractLsb' 128 64 ∧
  s.getMem 0x3218 = a.extractLsb' 192 64

private theorem packTopByte (x y : Word) :
    replaceByte x 7 (y.truncate 8) = ((x <<< 8) >>> 8) ||| (y <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [replaceByte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]

private theorem pureReturn (s : MachineState) (raw : BitVec 256) (pc : s.pc = 0x11e4)
    (dst : s.getReg .x12 = 0x3200#64) (hout : ResponseAt s raw) (div : s.getReg .x31 = 148#64) :
    let t := pack.res.toState s
    let u := t.setPC (t.getReg .x1 &&& ~~~1#64)
    Steps image s 8 11 u ∧
    u.getReg .x14 = nodeLo0 (merkleNodeOf raw) ∧ u.getReg .x15 = nodeLo1 (merkleNodeOf raw) ∧
    u.getReg .x14 = raw.extractLsb' 0 64 ∧ u.getReg .x28 = raw.extractLsb' 64 64 ∧ MemEqOutside scratch s u := by
  dsimp only
  have prep : Steps image s 7 10 (pack.res.toState s) :=
    path_steps pack trivial (pin_entry (entry s pc) dst)
  refine ⟨prep.trans (ret_step _ rfl), ?_, ?_, ?_, ?_, ?_⟩
  · exact hout.1.trans (merkleNodeOf_parts raw).1.symm
  · change replaceByte (s.getMem 0x3208) 7 ((rv64_remu (s.getMem 0x3210) (s.getReg .x31)).truncate 8) = _
    rw [packTopByte, show s.getMem 0x3208 = _ from hout.2.1, show s.getMem 0x3210 = _ from hout.2.2.1, div]
    exact (merkleNodeOf_parts raw).2.1.symm
  · exact hout.1
  · exact hout.2.1
  · exact staticFrame pack.res s scratch (by decide)

private theorem houtFromHash (s : MachineState) (ans : BitVec 256) (hd : s.getReg .x12 = 0x3200#64) :
    ResponseAt (writeHash s ans) ans := by
  have h := writeHash_getMem_words s ans
  rw [hd] at h
  exact h

/-! ### PIS-2 Coeffs & Horner / `gfMulSmall` Proofs -/

private structure CoeffsAt (s : MachineState) (a0 a1 a2 a3 : BitVec 128) : Prop where
  c0lo : s.getMem 0x3040 = a0.extractLsb' 0 64
  c0hi : s.getMem 0x3048 = a0.extractLsb' 64 64
  c1lo : s.getMem 0x3050 = a1.extractLsb' 0 64
  c1hi : s.getMem 0x3058 = a1.extractLsb' 64 64
  c2lo : s.getMem 0x3060 = a2.extractLsb' 0 64
  c2hi : s.getMem 0x3068 = a2.extractLsb' 64 64
  c3lo : s.getMem 0x3070 = a3.extractLsb' 0 64
  c3hi : s.getMem 0x3078 = a3.extractLsb' 64 64

private theorem CoeffsAt.of_memEq {s t : MachineState} {a0 a1 a2 a3 : BitVec 128}
    (hc : CoeffsAt s a0 a1 a2 a3)
    (hm : ∀ a : Word, 0x3040 ≤ a.toNat → a.toNat < 0x3080 → t.getMem a = s.getMem a) :
    CoeffsAt t a0 a1 a2 a3 :=
  ⟨(hm 0x3040 (by decide) (by decide)).trans hc.c0lo,
   (hm 0x3048 (by decide) (by decide)).trans hc.c0hi,
   (hm 0x3050 (by decide) (by decide)).trans hc.c1lo,
   (hm 0x3058 (by decide) (by decide)).trans hc.c1hi,
   (hm 0x3060 (by decide) (by decide)).trans hc.c2lo,
   (hm 0x3068 (by decide) (by decide)).trans hc.c2hi,
   (hm 0x3070 (by decide) (by decide)).trans hc.c3lo,
   (hm 0x3078 (by decide) (by decide)).trans hc.c3hi⟩

private theorem gm_one_step (s : MachineState) (acc v : BitVec 128) (c rem : Nat)
    (hc : c < 32) (hrem : 0 < rem) (hremLe : rem ≤ 5)
    (hpc : s.pc = 0x10f0)
    (ht1 : s.getReg .x6 = acc.extractLsb' 0 64)
    (ht2 : s.getReg .x7 = acc.extractLsb' 64 64)
    (ha4 : s.getReg .x14 = v.extractLsb' 0 64)
    (ha5 : s.getReg .x15 = v.extractLsb' 64 64)
    (ht4 : s.getReg .x29 = BitVec.ofNat 64 c)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 rem) :
    let acc' := acc ^^^ (if c % 2 = 1 then v else 0#128)
    ∃ k t, k ≤ 14 ∧ Steps image s k k t ∧
      t.pc = (if rem = 1 then 0x1128 else 0x10f0) ∧
      t.getReg .x6 = acc'.extractLsb' 0 64 ∧
      t.getReg .x7 = acc'.extractLsb' 64 64 ∧
      t.getReg .x14 = (gfMulX v).extractLsb' 0 64 ∧
      t.getReg .x15 = (gfMulX v).extractLsb' 64 64 ∧
      t.getReg .x29 = BitVec.ofNat 64 (c / 2) ∧
      t.getReg .x17 = BitVec.ofNat 64 (rem - 1) ∧
      RegsPreserved [.x6, .x7, .x14, .x15, .x17, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro acc'
  let s1 := gmCheck.res.toState s
  have h1 : Steps image s 2 2 s1 :=
    block_steps gmCheck (atPC _ 60 rfl (by decide)) trivial (entry s hpc)
  have hbit : BitVec.ofNat 64 c &&& 1#64 = BitVec.ofNat 64 (c % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_small (by omega), Nat.and_one_is_mod]
  have hs1r : ∀ r, r ≠ .x30 → s1.getReg r = s.getReg r := fun r hr => by
    cases r <;> first | rfl | exact absurd rfl hr
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hmid : ∃ k2 s2, k2 ≤ 2 ∧ Steps image s1 k2 k2 s2 ∧ s2.pc = 0x1100 ∧
      s2.getReg .x6 = acc'.extractLsb' 0 64 ∧ s2.getReg .x7 = acc'.extractLsb' 64 64 ∧
      s2.getReg .x14 = v.extractLsb' 0 64 ∧ s2.getReg .x15 = v.extractLsb' 64 64 ∧
      s2.getReg .x29 = BitVec.ofNat 64 c ∧ s2.getReg .x17 = BitVec.ofNat 64 rem ∧
      RegsPreserved [.x6, .x7, .x30] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
    by_cases hodd : c % 2 = 1
    · have hs1pc : s1.pc = 0x10f8 := by
        change (if (s.getReg .x29 &&& 1#64) == 0#64 then (0x1100 : Word) else 0x10f8) = _
        rw [ht4, hbit, hodd]; decide
      let s2 := gmXor.res.toState s1
      have h2 : Steps image s1 2 2 s2 := path_steps gmXor trivial (entry s1 hs1pc)
      refine ⟨2, s2, le_rfl, h2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
      · change s1.getReg .x6 ^^^ s1.getReg .x14 = _
        rw [hs1r .x6 (by decide), hs1r .x14 (by decide), ht1, ha4]
        simp only [acc', hodd, ↓reduceIte, bv128_xor_extractLo]
      · change s1.getReg .x7 ^^^ s1.getReg .x15 = _
        rw [hs1r .x7 (by decide), hs1r .x15 (by decide), ht2, ha5]
        simp only [acc', hodd, ↓reduceIte, bv128_xor_extractHi]
      · exact (hs1r .x14 (by decide)).trans ha4
      · exact (hs1r .x15 (by decide)).trans ha5
      · exact (hs1r .x29 (by decide)).trans ht4
      · exact (hs1r .x17 (by decide)).trans ha7
      · intro r hr; cases r <;> first | rfl | exact absurd (by decide) hr
    · have heven : c % 2 = 0 := by omega
      have hs1pc : s1.pc = 0x1100 := by
        change (if (s.getReg .x29 &&& 1#64) == 0#64 then (0x1100 : Word) else 0x10f8) = _
        rw [ht4, hbit, heven]; decide
      refine ⟨0, s1, by decide, Steps.refl _, hs1pc, ?_, ?_,
        (hs1r .x14 (by decide)).trans ha4, (hs1r .x15 (by decide)).trans ha5,
        (hs1r .x29 (by decide)).trans ht4, (hs1r .x17 (by decide)).trans ha7,
        fun _ _ => rfl, fun _ => rfl⟩
      · rw [hs1r .x6 (by decide), ht1]; simp [acc', hodd]
      · rw [hs1r .x7 (by decide), ht2]; simp [acc', hodd]
  obtain ⟨k2, s2, hk2, h2, hs2pc, hs2_6, hs2_7, hs2_14, hs2_15, hs2_29, hs2_17, hreg2, hmem2⟩ := hmid
  set s3 := gmShift.res.toState s2 with hs3
  have h3 : Steps image s2 9 9 s3 := path_steps gmShift trivial (entry s2 hs2pc)
  have hs3_pc : s3.pc = 0x1124 := by rw [hs3]; rfl
  have hs3_17 : s3.getReg .x17 = BitVec.ofNat 64 (rem - 1) := by
    rw [hs3]; change s2.getReg .x17 + 0xffffffffffffffff#64 = _
    rw [hs2_17]
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
    simpa using bv_ofNat_add_neg1 (n := r') (by omega)
  have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (c / 2) := by
    rw [hs3]; change s2.getReg .x29 >>> 1 = _
    rw [hs2_29]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_small (by omega : c < 0x10000000),
      bv_ofNat_toNat_small (by omega : c / 2 < 0x10000000)]
  have hs3_14 : s3.getReg .x14 = (gfMulX v).extractLsb' 0 64 := by
    rw [hs3]; change (s2.getReg .x14 <<< 1) ^^^ ((s2.getReg .x15).sshiftRight 63 &&& 0x87#64) = _
    rw [hs2_14, hs2_15, gfMulX_extractLo]
  have hs3_15 : s3.getReg .x15 = (gfMulX v).extractLsb' 64 64 := by
    rw [hs3]; change (s2.getReg .x15 <<< 1) ||| (s2.getReg .x14 >>> 63) = _
    rw [hs2_14, hs2_15, gfMulX_extractHi]
  have hreg3 : RegsPreserved [.x14, .x15, .x17, .x29, .x30, .x31] s2 s3 := by
    rw [hs3]; exact SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := by rw [hs3]; exact SymState.memEq_of_nil (by decide) s2 _
  set t := gmLoopBr.res.toState s3 with ht
  have h4 : Steps image s3 1 1 t :=
    block_steps gmLoopBr (atPC _ 73 rfl (by decide)) trivial (entry s3 hs3_pc)
  have hreg4 : ∀ r, t.getReg r = s3.getReg r := fun r => by
    rw [ht]; exact SymState.regsPreserved (clob := []) (by decide) s3 _ r List.not_mem_nil
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := by rw [ht]; exact SymState.memEq_of_nil (by decide) s3 _
  have htpc : t.pc = if rem = 1 then 0x1128 else 0x10f0 := by
    rw [ht]; unfold Result.toState; rw [SymState.toState_pc]
    simp only [gmLoopBr.res, E.eval, CmpOp.eval, hs3_17]
    by_cases hr1 : rem = 1
    · subst hr1; decide
    · rw [if_neg hr1, bne_iff_ne.mpr (ofNat64_ne (by omega) (by decide) (by omega))]; rfl
  refine ⟨2 + k2 + 9 + 1, t, by omega, ((h1.trans h2).trans h3).trans h4, htpc,
    (hreg4 .x6).trans ((hreg3 .x6 (by decide)).trans hs2_6),
    (hreg4 .x7).trans ((hreg3 .x7 (by decide)).trans hs2_7),
    (hreg4 .x14).trans hs3_14, (hreg4 .x15).trans hs3_15,
    (hreg4 .x29).trans hs3_29, (hreg4 .x17).trans hs3_17, ?_,
    fun a => (hmem4 a).trans ((hmem3 a).trans ((hmem2 a).trans (hs1m a)))⟩
  intro r hr
  rw [hreg4 r, regsWeaken hreg3 (by decide) r hr, regsWeaken hreg2 (by decide) r hr,
    hs1r r (fun h => hr (by rw [h]; decide))]

private theorem gm_loop_spec :
    ∀ (rem c : Nat) (acc v : BitVec 128) (s : MachineState),
      c < 32 → 0 < rem → rem ≤ 5 → s.pc = 0x10f0 →
      s.getReg .x6 = acc.extractLsb' 0 64 → s.getReg .x7 = acc.extractLsb' 64 64 →
      s.getReg .x14 = v.extractLsb' 0 64 → s.getReg .x15 = v.extractLsb' 64 64 →
      s.getReg .x29 = BitVec.ofNat 64 c → s.getReg .x17 = BitVec.ofNat 64 rem →
      ∃ k t, k ≤ 14 * rem ∧ Steps image s k k t ∧ t.pc = 0x1128 ∧
        t.getReg .x6 = (acc ^^^ gfMulSmall rem v c).extractLsb' 0 64 ∧
        t.getReg .x7 = (acc ^^^ gfMulSmall rem v c).extractLsb' 64 64 ∧
        RegsPreserved [.x6, .x7, .x14, .x15, .x17, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h0; omega
  | succ rem ih =>
    intro c acc v s hc _ hle hpc ht1 ht2 ha4 ha5 ht4 ha7
    obtain ⟨k1, s1, hk1, h1, hs1pc, hs1_6, hs1_7, hs1_14, hs1_15, hs1_29, hs1_17, hreg1, hmem1⟩ :=
      gm_one_step s acc v c (rem + 1) hc (by omega) hle hpc ht1 ht2 ha4 ha5 ht4 ha7
    cases rem with
    | zero =>
      refine ⟨k1, s1, by omega, h1, by simpa using hs1pc, ?_, ?_, hreg1, hmem1⟩
      · simpa [gfMulSmall] using hs1_6
      · simpa [gfMulSmall] using hs1_7
    | succ rem' =>
      have hs1pc' : s1.pc = 0x10f0 := by rw [hs1pc, if_neg (by omega)]
      obtain ⟨k2, t, hk2, h2, htpc, ht6, ht7, hreg2, hmem2⟩ :=
        ih (c / 2) (acc ^^^ (if c % 2 = 1 then v else 0#128)) (gfMulX v) s1
          (by omega) (by omega) (by omega) hs1pc' hs1_6 hs1_7 hs1_14 hs1_15 hs1_29 hs1_17
      have hxor : (acc ^^^ (if c % 2 = 1 then v else 0#128)) ^^^ gfMulSmall (rem' + 1) (gfMulX v) (c / 2) =
          acc ^^^ gfMulSmall (rem' + 2) v c := by
        simp [gfMulSmall, BitVec.xor_assoc]
      refine ⟨k1 + k2, t, by omega, h1.trans h2, htpc,
        by rw [ht6, hxor], by rw [ht7, hxor],
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        fun a => (hmem2 a).trans (hmem1 a)⟩

private theorem horner_step (s : MachineState) (v coeff : BitVec 128) (c ptr : Nat)
    (hc : c < 22) (hptr : ptr = 0x3060 ∨ ptr = 0x3050 ∨ ptr = 0x3040)
    (hpc : s.pc = 0x10e0) (hgp : s.getReg .x3 = 0x3000#64)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 c)
    (ha4 : s.getReg .x14 = v.extractLsb' 0 64) (ha5 : s.getReg .x15 = v.extractLsb' 64 64)
    (ht3 : s.getReg .x28 = BitVec.ofNat 64 ptr)
    (hlo : s.getMem (BitVec.ofNat 64 ptr) = coeff.extractLsb' 0 64)
    (hhi : s.getMem (BitVec.ofNat 64 (ptr + 8)) = coeff.extractLsb' 64 64) :
    let res := gfMulSmall 5 v c ^^^ coeff
    ∃ k t, k ≤ 81 ∧ Steps image s k k t ∧
      t.pc = (if ptr = 0x3040 then 0x1144 else 0x10e0) ∧
      t.getReg .x14 = res.extractLsb' 0 64 ∧ t.getReg .x15 = res.extractLsb' 64 64 ∧
      t.getReg .x28 = BitVec.ofNat 64 (ptr - 16) ∧
      RegsPreserved [.x6, .x7, .x14, .x15, .x17, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro res
  set s1 := hornerInit.res.toState s with hs1
  have h1 : Steps image s 4 4 s1 := path_steps hornerInit trivial (entry s hpc)
  have hreg1 : RegsPreserved [.x6, .x7, .x17, .x29] s s1 := by
    rw [hs1]; exact SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := by rw [hs1]; exact SymState.memEq_of_nil (by decide) s _
  obtain ⟨k2, s2, hk2, h2, hs2pc, hs2_6, hs2_7, hreg2, hmem2⟩ :=
    gm_loop_spec 5 c 0#128 v s1 (by omega) (by decide) (by decide) (by rw [hs1]; rfl)
      (by rw [hs1]; simp [hornerInit.res, RegFile.get, E.eval])
      (by rw [hs1]; simp [hornerInit.res, RegFile.get, E.eval])
      ((hreg1 .x14 (by decide)).trans ha4) ((hreg1 .x15 (by decide)).trans ha5)
      (by rw [hs1]; exact hs6) (by rw [hs1]; rfl)
  have hs2_gp : s2.getReg .x3 = 0x3000#64 := (hreg2 .x3 (by decide)).trans ((hreg1 .x3 (by decide)).trans hgp)
  have hs2_t3 : s2.getReg .x28 = BitVec.ofNat 64 ptr := (hreg2 .x28 (by decide)).trans ((hreg1 .x28 (by decide)).trans ht3)
  have hadd_obl : hornerAdd.res.obligs s2 := by
    simp only [Result.obligs, hornerAdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_t3]
    rcases hptr with rfl | rfl | rfl <;> decide
  set s3 := hornerAdd.res.toState s2 with hs3
  have h3 : Steps image s2 6 6 s3 := path_steps hornerAdd hadd_obl (pin_entry (entry s2 hs2pc) hs2_gp)
  have hs3_pc : s3.pc = 0x1140 := by rw [hs3]; rfl
  have hptr_sub : BitVec.ofNat 64 ptr + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (ptr - 16) := by
    rcases hptr with rfl | rfl | rfl <;> decide
  have hptr8 : BitVec.ofNat 64 ptr + 8#64 = BitVec.ofNat 64 (ptr + 8) := by
    rcases hptr with rfl | rfl | rfl <;> decide
  have hs3_14 : s3.getReg .x14 = res.extractLsb' 0 64 := by
    rw [hs3]; change s2.getMem (s2.getReg .x28) ^^^ s2.getReg .x6 = _
    rw [hs2_t3, hmem2, hmem1, hlo, hs2_6, BitVec.zero_xor, BitVec.xor_comm]
    exact (bv128_xor_extractLo _ _).symm
  have hs3_15 : s3.getReg .x15 = res.extractLsb' 64 64 := by
    rw [hs3]; change s2.getMem (s2.getReg .x28 + 8#64) ^^^ s2.getReg .x7 = _
    rw [hs2_t3, hptr8, hmem2, hmem1, hhi, hs2_7, BitVec.zero_xor, BitVec.xor_comm]
    exact (bv128_xor_extractHi _ _).symm
  have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 (ptr - 16) := by
    rw [hs3]; change s2.getReg .x28 + 0xfffffffffffffff0#64 = _
    rw [hs2_t3, hptr_sub]
  have hs3_30 : s3.getReg .x30 = 0x3030#64 := by rw [hs3]; rfl
  have hreg3 : RegsPreserved [.x3, .x6, .x7, .x14, .x15, .x17, .x28, .x29, .x30, .x31] s2 s3 := by
    rw [hs3]; exact SymState.regsPreserved (by decide) s2 _
  have hs3_3 : s3.getReg .x3 = s2.getReg .x3 := (by rw [hs3]; rfl : s3.getReg .x3 = 0x3000#64).trans hs2_gp.symm
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := by rw [hs3]; exact SymState.memEq_of_nil (by decide) s2 _
  set t := hornerBr.res.toState s3 with ht
  have h4 : Steps image s3 1 1 t :=
    block_steps hornerBr (atPC _ 80 rfl (by decide)) trivial (entry s3 hs3_pc)
  have hreg4 : ∀ r, t.getReg r = s3.getReg r := fun r => by
    rw [ht]; exact SymState.regsPreserved (clob := []) (by decide) s3 _ r List.not_mem_nil
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := by rw [ht]; exact SymState.memEq_of_nil (by decide) s3 _
  have htpc : t.pc = if ptr = 0x3040 then 0x1144 else 0x10e0 := by
    rw [ht]; unfold Result.toState; rw [SymState.toState_pc]
    simp only [hornerBr.res, E.eval, CmpOp.eval, hs3_28, hs3_30]
    rcases hptr with rfl | rfl | rfl <;> decide
  refine ⟨4 + k2 + 6 + 1, t, by omega, ((h1.trans h2).trans h3).trans h4, htpc,
    (hreg4 .x14).trans hs3_14, (hreg4 .x15).trans hs3_15, (hreg4 .x28).trans hs3_28, ?_,
    fun a => (hmem4 a).trans ((hmem3 a).trans ((hmem2 a).trans (hmem1 a)))⟩
  intro r hr
  have h32 : s3.getReg r = s2.getReg r := by
    by_cases h3r : r = .x3
    · subst h3r; exact hs3_3
    · exact hreg3 r (fun h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | h'
        · exact h3r rfl
        · exact hr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h'))
  rw [hreg4 r, h32, regsWeaken hreg2 (by decide) r hr, regsWeaken hreg1 (by decide) r hr]

private theorem horner_eval (s : MachineState) (a0 a1 a2 a3 : BitVec 128) (c : Nat)
    (hc : c < 22) (hpc : s.pc = 0x10d4) (hgp : s.getReg .x3 = 0x3000#64)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 c) (hcoeffs : CoeffsAt s a0 a1 a2 a3) :
    ∃ k t, k ≤ 246 ∧ Steps image s k k t ∧ t.pc = 0x1144 ∧
      t.getReg .x14 = (pisStart a0 a1 a2 a3 c).extractLsb' 0 64 ∧
      t.getReg .x15 = (pisStart a0 a1 a2 a3 c).extractLsb' 64 64 ∧
      RegsPreserved [.x6, .x7, .x14, .x15, .x17, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  let s0 := chainHornerInit.res.toState s
  have h0 : Steps image s 3 3 s0 := path_steps chainHornerInit trivial (pin_entry (entry s hpc) hgp)
  have hs0r : RegsPreserved [.x14, .x15, .x28] s s0 := fun r hr => by
    cases r <;> first | rfl | exact hgp.symm | exact absurd (by decide) hr
  obtain ⟨k1, s1, hk1, h1, hs1pc, hs1_14, hs1_15, hs1_28, hreg1, hmem1⟩ :=
    horner_step s0 a3 a2 c 0x3060 hc (Or.inl rfl) rfl
      ((hs0r .x3 (by decide)).trans hgp) ((hs0r .x22 (by decide)).trans hs6)
      hcoeffs.c3lo hcoeffs.c3hi rfl hcoeffs.c2lo hcoeffs.c2hi
  obtain ⟨k2, s2, hk2, h2, hs2pc, hs2_14, hs2_15, hs2_28, hreg2, hmem2⟩ :=
    horner_step s1 (gfMulSmall 5 a3 c ^^^ a2) a1 c 0x3050 hc (Or.inr (Or.inl rfl))
      (by simpa using hs1pc) ((hreg1 .x3 (by decide)).trans ((hs0r .x3 (by decide)).trans hgp))
      ((hreg1 .x22 (by decide)).trans ((hs0r .x22 (by decide)).trans hs6))
      hs1_14 hs1_15 hs1_28 ((hmem1 _).trans hcoeffs.c1lo) ((hmem1 _).trans hcoeffs.c1hi)
  obtain ⟨k3, s3, hk3, h3, hs3pc, hs3_14, hs3_15, _, hreg3, hmem3⟩ :=
    horner_step s2 (gfMulSmall 5 (gfMulSmall 5 a3 c ^^^ a2) c ^^^ a1) a0 c 0x3040 hc (Or.inr (Or.inr rfl))
      (by simpa using hs2pc)
      ((hreg2 .x3 (by decide)).trans ((hreg1 .x3 (by decide)).trans ((hs0r .x3 (by decide)).trans hgp)))
      ((hreg2 .x22 (by decide)).trans ((hreg1 .x22 (by decide)).trans ((hs0r .x22 (by decide)).trans hs6)))
      hs2_14 hs2_15 hs2_28 ((hmem2 _).trans ((hmem1 _).trans hcoeffs.c0lo))
      ((hmem2 _).trans ((hmem1 _).trans hcoeffs.c0hi))
  refine ⟨3 + k1 + k2 + k3, s3, by omega, ((h0.trans h1).trans h2).trans h3,
    by simpa using hs3pc, hs3_14, hs3_15, ?_, fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩
  intro r hr
  rw [hreg3 r hr, hreg2 r hr, hreg1 r hr,
    hs0r r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))]

/-! ### WOTS Chain Execution (`rc_loop`, 42 steps) -/

private structure LeafFixed (s : MachineState) (seed : BitVec 128) (leaf : Nat) (sp ret : Word) : Prop where
  env : Env s seed
  stack : s.getReg .x2 = sp
  height : s.getReg .x18 = 0#64
  index : s.getReg .x19 = BitVec.ofNat 64 leaf
  ret : s.getReg .x1 = ret
  header : s.getReg .x24 = leafHdr leaf

private theorem LeafFixed.keep {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (h : LeafFixed s seed leaf sp ret)
    (reg : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t)
    (m : MemEqOutside scratch s t) : LeafFixed t seed leaf sp ret :=
  ⟨h.env.keep (reg .x3 (by decide)) (reg .x5 (by decide))
     ((reg .x12 (by decide)).trans h.env.response) ((reg .x11 (by decide)).trans h.env.requestLen) m,
   (reg .x2 (by decide)).trans h.stack,
   (reg .x18 (by decide)).trans h.height,
   (reg .x19 (by decide)).trans h.index,
   (reg .x1 (by decide)).trans h.ret,
   (reg .x24 (by decide)).trans h.header⟩

private abbrev payload (s : MachineState) (i : Nat) : Word × Word :=
  (s.getMem (BitVec.ofNat 64 (0x410 + 16 * i)), s.getMem (BitVec.ofNat 64 (0x418 + 16 * i)))

private abbrev nodeWords (a : Node) : Word × Word := (nodeLo0 a, nodeLo1 a)

private def packedLeafMask (ends : List Node) : Word :=
  BitVec.ofNat 64 (hiMaskOf ends) <<< 40

private theorem orSwap (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem packedLeafMask_append (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafMask (ends ++ [e]) =
      packedLeafMask ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (40 + ends.length)) := by
  unfold packedLeafMask
  rw [← hiMaskOf_or_append ends e (by omega), BitVec.shiftLeft_or_distrib]
  apply congrArg (BitVec.ofNat 64 (hiMaskOf ends) <<< 40 ||| ·)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h40 : i < 40
  · have h40l : i < 40 + ends.length := by omega
    simp [h40, h40l]
  · by_cases h40l : i < 40 + ends.length
    · have h1' : i - 40 < ends.length := by omega
      simp [h40, h40l, h1']
    · have h1' : ¬(i - 40 < ends.length) := by omega
      simp [h40, h40l, h1', show i - 40 < 64 by omega, show i - 40 - ends.length = i - (40 + ends.length) by omega]

private def packedLeafHeader (leaf : Nat) (ends : List Node) : Word :=
  packedLeafMask ends ||| (leafHdr leaf ||| 256#64)

private theorem packedLeafHeader_append (leaf : Nat) (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafHeader leaf (ends ++ [e]) =
      packedLeafHeader leaf ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (40 + ends.length)) := by
  unfold packedLeafHeader
  rw [packedLeafMask_append ends e hc, orSwap]

private structure EndTable (s : MachineState) (leaf : Nat) (ends : List Node) : Prop where
  count : s.getReg .x22 = BitVec.ofNat 64 ends.length
  mask : s.getReg .x25 = packedLeafHeader leaf ends
  words : ∀ i (hi : i < ends.length), payload s i = nodeWords ends[i]

private theorem slot_addr (base c : Nat) :
    (BitVec.ofNat 64 c <<< 4) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * c) := by
  rw [wordShl, bv_ofNat_add]
  congr 1
  omega

private theorem slot_ne (base j c : Nat) (hj : j < 22) (hc : c < 22) (hb : base ≤ 0x418)
    (diff : j ≠ c) : BitVec.ofNat 64 (base + 16 * j) ≠ BitVec.ofNat 64 (base + 16 * c) :=
  ofNat64_ne (by omega) (by omega) (by omega)

private theorem seed_hi (w : BitVec 128) : nodeHiBit (seedNode w) = 0 := nodeHiBit_seedNode w

private def chainClob : List Reg := [.x6, .x7, .x14, .x15, .x16, .x29, .x31]

private structure ChainReady (s : MachineState) (seed : BitVec 128)
    (leaf ci k : Nat) (nd : Node) : Prop where
  env : Env s seed
  pc : s.pc = 0x1160
  base : s.getReg .x10 = 0x3000#64
  header : s.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0
  step : s.getReg .x29 = BitVec.ofNat 64 k
  limit : s.getReg .x30 = 42#64
  divisor : s.getReg .x31 = (if k = 0 then 176#64 else 148#64)
  lo0 : s.getReg .x14 = nodeLo0 nd
  lo1 : s.getReg .x15 = nodeLo1 nd
  hi : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)

private theorem rcStep {s : MachineState} {seed : BitVec 128} {leaf ci k : Nat} {nd : Node}
    (st : ChainReady s seed leaf ci k nd) (hl : leaf < 512) (hc : ci < 22) (hk : k < 42) :
    Run s (hQuery (wireF 3 0 leaf ci k nd)) 20 152 (fun t ans =>
      let nd' := chainRed k ans
      t.pc = (if k + 1 < 42 then 0x1160 else 0x11b0) ∧
      t.getReg .x14 = nodeLo0 nd' ∧ t.getReg .x15 = nodeLo1 nd' ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd') ∧
      t.getReg .x29 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x31 = 148#64 ∧
      RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t) := by
  let call := rcPrep.res.toState s
  have prep : Steps image s 7 7 call := path_steps rcPrep trivial (gp_entry st.env st.pc)
  have hhdr : ((s.getReg .x29 <<< 33) ||| s.getReg .x28) ||| (s.getReg .x16 <<< 40) =
      packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci k (hiMaskOf [nd]) := by
    rw [st.step, st.header, st.hi, BitVec.or_comm _ (packHdr0 _ _ _ _ _ _ _)]
    exact packHdr0_step_hi_or KIND_F_HT 3 leaf ci k nd (by decide) (by decide) (by omega) (by omega) (by omega)
  have packet : hashInput call = wireF 3 0 leaf ci k nd := by
    unfold wireF
    apply hashInput_eq_mkQuery call 0x3000 1 (by decide) _ st.base st.env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · change ((s.getReg .x29 <<< 33) ||| s.getReg .x28) ||| (s.getReg .x16 <<< 40) = _
      exact hhdr
    · exact st.env.clean 0x3008 (by decide)
    · exact st.lo0
    · exact st.lo1
    · exact st.env.clean 0x3020 (by decide)
    · exact st.env.clean 0x3028 (by decide)
    · exact st.env.clean 0x3030 (by decide)
    · exact st.env.clean 0x3038 (by decide)
  have valid : hashArgumentsValid call = true :=
    hashArgumentsValid_of call 0x3000 0x3200 1 st.base st.env.requestLen st.env.response
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have frame0 : MemEqOutside chainScratch s call := staticFrame rcPrep.res s chainScratch (by decide)
  have hregC : RegsPreserved [.x3, .x6, .x7] s call := SymState.regsPreserved (by decide) s _
  have hcall3 : call.getReg .x3 = s.getReg .x3 := (rfl : call.getReg .x3 = 0x3000#64).trans st.env.gp.symm
  have callHash := Run.hash (path_ecall rcPrep trivial rfl) st.env.service valid packet
  have tail (u : MachineState) (ans : BitVec 256) (hu : u = writeHash call ans) :
      Run u (pure ans) 12 15 (fun t a =>
        t.pc = (if k + 1 < 42 then 0x1160 else 0x11b0) ∧
        t.getReg .x14 = nodeLo0 (chainRed k a) ∧ t.getReg .x15 = nodeLo1 (chainRed k a) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainRed k a)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x31 = 148#64 ∧
        RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t) := by
    subst u
    set u := writeHash call ans with hu_def
    have hpcu : u.pc = 0x1180 := by rw [hu_def]; change (0x117c#64 : Word) + 4#64 = _; decide
    have hu12 : u.getReg .x12 = 0x3200#64 := by rw [hu_def]; exact st.env.response
    have hu29 : u.getReg .x29 = BitVec.ofNat 64 k := by rw [hu_def]; exact st.step
    have hu30 : u.getReg .x30 = 42#64 := by rw [hu_def]; exact st.limit
    have hu31 : u.getReg .x31 = (if k = 0 then 176#64 else 148#64) := by rw [hu_def]; exact st.divisor
    have hregU : ∀ r, u.getReg r = call.getReg r := fun _ => by rw [hu_def]; rfl
    have hw : ResponseAt u ans := by rw [hu_def]; exact houtFromHash call ans st.env.response
    set v := rcReduce.res.toState u with hv
    have hstep1 : Steps image u 11 14 v := path_steps rcReduce trivial (pin_entry (entry u hpcu) hu12)
    have hv_pc : v.pc = 0x11ac := by rw [hv]; rfl
    have hv_29 : v.getReg .x29 = BitVec.ofNat 64 (k + 1) := by
      rw [hv]; change u.getReg .x29 + 1#64 = _; rw [hu29, bv_ofNat_add]
    have hv_31 : v.getReg .x31 = 148#64 := by rw [hv]; rfl
    have hv_parts : v.getReg .x14 = nodeLo0 (chainRed k ans) ∧
        v.getReg .x15 = nodeLo1 (chainRed k ans) ∧
        v.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainRed k ans)) := by
      rw [hv]
      change u.getMem 0x3200 = _ ∧
        (((u.getMem 0x3208 <<< 7) >>> 7) ||| (rv64_remu (u.getMem 0x3210) (u.getReg .x31) <<< 57)) = _ ∧
        (rv64_remu (u.getMem 0x3210) (u.getReg .x31) >>> 7) = _
      rw [hw.1, hw.2.1, hw.2.2.1, hu31]
      unfold chainRed
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte]; exact ⟨(step1NodeOf_parts ans).1.symm, (step1NodeOf_parts ans).2.1.symm, (step1NodeOf_parts ans).2.2.symm⟩
      · simp only [hk0, ↓reduceIte]; exact ⟨(chainNodeOf_parts ans).1.symm, (chainNodeOf_parts ans).2.1.symm, (chainNodeOf_parts ans).2.2.symm⟩
    have hregV : RegsPreserved [.x6, .x12, .x14, .x15, .x16, .x29, .x31] u v := by
      rw [hv]; exact SymState.regsPreserved (by decide) u _
    have hv_12 : v.getReg .x12 = u.getReg .x12 := (by rw [hv]; rfl : v.getReg .x12 = 0x3200#64).trans hu12.symm
    have hmemV : ∀ a, v.getMem a = u.getMem a := by rw [hv]; exact SymState.memEq_of_nil (by decide) u _
    set t := rcBr.res.toState v with ht
    have hstep2 : Steps image v 1 1 t :=
      block_steps rcBr (atPC _ 107 rfl (by decide)) trivial (entry v hv_pc)
    have hregT : ∀ r, t.getReg r = v.getReg r := fun r => by
      rw [ht]; exact SymState.regsPreserved (clob := []) (by decide) v _ r List.not_mem_nil
    have hmemT : ∀ a, t.getMem a = v.getMem a := by rw [ht]; exact SymState.memEq_of_nil (by decide) v _
    have htpc : t.pc = if k + 1 < 42 then 0x1160 else 0x11b0 := by
      rw [ht]; unfold Result.toState; rw [SymState.toState_pc]
      simp only [rcBr.res, E.eval, CmpOp.eval, hv_29, hregV .x30 (by decide), hu30]
      by_cases hlt : k + 1 < 42
      · rw [if_pos hlt, bne_iff_ne.mpr (ofNat64_ne (by omega) (by decide) (by omega))]; rfl
      · have heq : k + 1 = 42 := by omega
        rw [if_neg hlt, heq]; decide
    have hreg : RegsPreserved chainClob s t := fun r hr => by
      have hv_r : v.getReg r = u.getReg r := by
        by_cases h12r : r = .x12
        · subst h12r; exact hv_12
        · exact hregV r (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hr (by decide)
            · exact h12r rfl
            · exact hr (by decide)
            · exact hr (by decide)
            · exact hr (by decide)
            · exact hr (by decide)
            · exact hr (by decide))
      have hc_r : call.getReg r = s.getReg r := by
        by_cases h3r : r = .x3
        · subst h3r; exact hcall3
        · exact hregC r (fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl
            · exact h3r rfl
            · exact hr (by decide)
            · exact hr (by decide))
      rw [hregT r, hv_r, hregU r, hc_r]
    have hmem : MemEqOutside chainScratch s t :=
      (frame0.trans (MemEqOutside.grow (by rw [hu_def]; exact hashFrame call ans 0x3200 st.env.response (by decide)) (by decide))).trans
        (fun a _ => (hmemT a).trans (hmemV a))
    refine (Run.done ans (hstep1.trans hstep2)).weaken le_rfl le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨htpc, (hregT .x14).trans hv_parts.1, (hregT .x15).trans hv_parts.2.1,
      (hregT .x16).trans hv_parts.2.2, (hregT .x29).trans hv_29, (hregT .x31).trans hv_31, hreg, hmem⟩
  have combined := (Run.pre prep (callHash.bind tail)).weaken (k' := 20) (c' := 152) (by decide)
    (by change 7 + (130 * 1 + 15) ≤ 152; decide) (fun _ _ h => h)
  simpa only [bind_pure] using combined

private theorem rcLoop (seed : BitVec 128) (leaf ci : Nat) (hl : leaf < 512) (hc : ci < 22) :
    ∀ rem k nd s, 0 < rem → k + rem = 42 → ChainReady s seed leaf ci k nd →
      Run s (htChainM 3 0 leaf ci k rem nd) (20 * rem) (152 * rem) (fun t e =>
        t.pc = 0x11b0 ∧
        t.getReg .x14 = nodeLo0 e ∧ t.getReg .x15 = nodeLo1 e ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
        t.getReg .x31 = 148#64 ∧
        RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h0; omega
  | succ rem ih =>
    intro k nd s _ hkr st
    have step := rcStep st hl hc (by omega)
    cases rem with
    | zero =>
      simp only [htChainM, ← map_eq_bind_pure_comp]
      refine (step.map (chainRed k)).weaken (by omega) (by omega) ?_
      rintro t _ ⟨ans, ⟨hpc, h14, h15, h16, _, h31, hreg, hmem⟩, rfl⟩
      exact ⟨by simpa [show ¬(k + 1 < 42) by omega] using hpc, h14, h15, h16, h31, hreg, hmem⟩
    | succ rem' =>
      rw [htChainM]
      refine (step.bind (k' := 20 * (rem' + 1)) (c' := 152 * (rem' + 1)) fun u ans hu => ?_).weaken
        (by omega) (by omega) (fun _ _ h => h)
      obtain ⟨upc, u14, u15, u16, u29, u31, ureg, umem⟩ := hu
      have ust : ChainReady u seed leaf ci (k + 1) (chainRed k ans) :=
        ⟨st.env.keep (ureg .x3 (by decide)) (ureg .x5 (by decide))
           ((ureg .x12 (by decide)).trans st.env.response) ((ureg .x11 (by decide)).trans st.env.requestLen)
           (MemEqOutside.grow umem (by decide)),
         by simpa [show k + 1 < 42 by omega] using upc,
         (ureg .x10 (by decide)).trans st.base,
         (ureg .x28 (by decide)).trans st.header,
         u29, (ureg .x30 (by decide)).trans st.limit,
         by simpa using u31, u14, u15, u16⟩
      exact (ih (k + 1) (chainRed k ans) u (by omega) (by omega) ust).weaken le_rfl le_rfl fun t e ht =>
        ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1,
         ureg.trans ht.2.2.2.2.2.1 (fun _ h => h) (fun _ h => h),
         umem.trans ht.2.2.2.2.2.2⟩

/-! ### Full Chain Loop (`chain_outer`, 22 chains) -/

private theorem table_append {s t : MachineState} {leaf : Nat} {ends : List Node} (e : Node)
    (tab : EndTable s leaf ends) (hc : ends.length < 22)
    (count : t.getReg .x22 = BitVec.ofNat 64 (ends.length + 1))
    (mask : t.getReg .x25 = s.getReg .x25 ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (40 + ends.length)))
    (mem : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (0x418 + 16 * ends.length) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410 + 16 * ends.length) then nodeLo0 e else s.getMem a) :
    EndTable t leaf (ends ++ [e]) := by
  refine ⟨by rw [List.length_append]; simpa using count, ?_, ?_⟩
  · rw [mask, tab.mask, packedLeafHeader_append leaf ends e hc]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases last : i = ends.length
    · subst last
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      have ne : BitVec.ofNat 64 (0x410 + 16 * ends.length) ≠ BitVec.ofNat 64 (0x418 + 16 * ends.length) :=
        ofNat64_ne (by omega) (by omega) (by omega)
      exact Prod.ext (by change t.getMem _ = _; rw [mem, if_neg ne, if_pos rfl])
        (by change t.getMem _ = _; rw [mem, if_pos rfl])
    · have hi' : i < ends.length := by omega
      simp only [List.getElem_append_left hi']
      have n1 : BitVec.ofNat 64 (0x410 + 16 * i) ≠ BitVec.ofNat 64 (0x418 + 16 * ends.length) :=
        ofNat64_ne (by omega) (by omega) (by omega)
      have n2 : BitVec.ofNat 64 (0x410 + 16 * i) ≠ BitVec.ofNat 64 (0x410 + 16 * ends.length) :=
        slot_ne 0x410 i ends.length (by omega) hc (by decide) last
      have n3 : BitVec.ofNat 64 (0x418 + 16 * i) ≠ BitVec.ofNat 64 (0x418 + 16 * ends.length) :=
        slot_ne 0x418 i ends.length (by omega) hc (by decide) last
      have n4 : BitVec.ofNat 64 (0x418 + 16 * i) ≠ BitVec.ofNat 64 (0x410 + 16 * ends.length) :=
        ofNat64_ne (by omega) (by omega) (by omega)
      exact Prod.ext (by change t.getMem _ = _; rw [mem, if_neg n1, if_neg n2]; exact congrArg Prod.fst (tab.words i hi'))
        (by change t.getMem _ = _; rw [mem, if_neg n3, if_neg n4]; exact congrArg Prod.snd (tab.words i hi'))

private theorem oneChainRun {s : MachineState} {seed a0 a1 a2 a3 : BitVec 128}
    {leaf : Nat} {sp ret : Word} {ends : List Node}
    (lk : LeafFixed s seed leaf sp ret) (hcoeffs : CoeffsAt s a0 a1 a2 a3)
    (tab : EndTable s leaf ends) (hl : leaf < 512) (hc : ends.length < 22) (hpc : s.pc = 0x10d4) :
    Run s (htLeafOneChainM 3 0 leaf ends.length none (seedNode (pisStart a0 a1 a2 a3 ends.length)))
      1110 6650 (fun t res =>
        t.pc = (if ends.length + 1 < 22 then 0x10d4 else 0x11d4) ∧
        LeafFixed t seed leaf sp ret ∧ CoeffsAt t a0 a1 a2 a3 ∧
        EndTable t leaf (ends ++ [res.1]) ∧ res.2 = none ∧
        t.getReg .x31 = 148#64 ∧ MemEqOutside scratch s t) := by
  let c := ends.length
  obtain ⟨kH, s1, hkH, hH, hs1pc, hs1_14, hs1_15, hregH, hmemH⟩ :=
    horner_eval s a0 a1 a2 a3 c hc hpc lk.env.gp tab.count hcoeffs
  have hs1_gp : s1.getReg .x3 = 0x3000#64 := (hregH .x3 (by decide)).trans lk.env.gp
  set s2 := rcInit.res.toState s1 with hs2
  have hInit : Steps image s1 7 7 s2 := path_steps rcInit trivial (pin_entry (entry s1 hs1pc) hs1_gp)
  have hregInit : RegsPreserved [.x3, .x10, .x16, .x28, .x29, .x30, .x31] s1 s2 := by
    rw [hs2]; exact SymState.regsPreserved (by decide) s1 _
  have hs2_3 : s2.getReg .x3 = s1.getReg .x3 := (by rw [hs2]; rfl : s2.getReg .x3 = 0x3000#64).trans hs1_gp.symm
  have hreg12 : RegsPreserved [.x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s s2 := fun r hr => by
    have h21 : s2.getReg r = s1.getReg r := by
      by_cases h3r : r = .x3
      · subst h3r; exact hs2_3
      · exact hregInit r (fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h3r rfl
          · exact hr (by decide)
          · exact hr (by decide)
          · exact hr (by decide)
          · exact hr (by decide)
          · exact hr (by decide)
          · exact hr (by decide))
    rw [h21, regsWeaken hregH (by decide) r hr]
  have hmem12 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    ((by rw [hs2]; exact SymState.memEq_of_nil (by decide) s1 _ a) : s2.getMem a = s1.getMem a).trans (hmemH a)
  have hcr : ChainReady s2 seed leaf c 0 (seedNode (pisStart a0 a1 a2 a3 c)) :=
    ⟨lk.env.keep (hreg12 .x3 (by decide)) (hreg12 .x5 (by decide))
       ((hreg12 .x12 (by decide)).trans lk.env.response) ((hreg12 .x11 (by decide)).trans lk.env.requestLen)
       (fun a _ => hmem12 a),
     by rw [hs2]; rfl, by rw [hs2]; rfl,
     by rw [hs2]; change (s1.getReg .x22 <<< 28) ||| s1.getReg .x24 = _
        rw [hregH .x22 (by decide), tab.count, hregH .x24 (by decide), lk.header]
        exact chainHdr leaf c hl hc,
     by rw [hs2]; rfl, by rw [hs2]; rfl, by rw [hs2]; rfl,
     by rw [hs2]; exact hs1_14.trans (Machine.MemPreds.seedNode_parts _).1.symm,
     by rw [hs2]; exact hs1_15.trans (Machine.MemPreds.seedNode_parts _).2.1.symm,
     by rw [hs2, seed_hi]; rfl⟩
  have hrc := rcLoop seed leaf c hl hc 42 0 (seedNode (pisStart a0 a1 a2 a3 c)) s2 (by decide) rfl hcr
  unfold htLeafOneChainM
  simp only [show htW 3 - 1 = 42 from rfl]
  refine (Run.pre (hH.trans hInit) (hrc.bind (k' := 9) (c' := 9) fun u e hu => ?_)).weaken
    (by omega) (by omega) (fun _ _ h => h)
  obtain ⟨upc, u14, u15, u16, u31, ureg, umem⟩ := hu
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 c :=
    (ureg .x22 (by decide)).trans ((hreg12 .x22 (by decide)).trans tab.count)
  have hu25 : u.getReg .x25 = packedLeafHeader leaf ends :=
    (ureg .x25 (by decide)).trans ((hreg12 .x25 (by decide)).trans tab.mask)
  have hsaveObl : chainSave.res.obligs u := by
    change accessValid ((u.getReg .x22 <<< 4) + 1048#64) 8 = true ∧
      accessValid ((u.getReg .x22 <<< 4) + 1040#64) 8 = true
    rw [hu22, slot_addr 1048 c, slot_addr 1040 c]
    exact ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
             (by rw [bv_ofNat_toNat_small (by omega)]; omega),
           accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega)
             (by rw [bv_ofNat_toNat_small (by omega)]; omega)⟩
  set v := chainSave.res.toState u with hv
  have hsave : Steps image u 8 8 v := path_steps chainSave hsaveObl (entry u upc)
  have hv_pc : v.pc = 0x11d0 := by rw [hv]; rfl
  have hv_22 : v.getReg .x22 = BitVec.ofNat 64 (c + 1) := by
    rw [hv]; change u.getReg .x22 + 1#64 = _; rw [hu22, bv_ofNat_add]
  have hv_6 : v.getReg .x6 = 22#64 := by rw [hv]; rfl
  have hv_25 : v.getReg .x25 = s.getReg .x25 ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (40 + c)) := by
    rw [hv]; change u.getReg .x25 ||| (u.getReg .x16 <<< ((u.getReg .x22 + 40#64).toNat % 64)) = _
    rw [hu25, tab.mask, u16, hu22, bv_ofNat_add,
      bv_ofNat_toNat_small (by omega : c + 40 < 0x10000000), Nat.mod_eq_of_lt (by omega), Nat.add_comm c 40]
  have hregV : RegsPreserved [.x6, .x22, .x25] u v := by
    rw [hv]; exact SymState.regsPreserved (by decide) u _
  set t := chainBr.res.toState v with ht
  have hbr : Steps image v 1 1 t := block_steps chainBr (atPC _ 116 rfl (by decide)) trivial (entry v hv_pc)
  have hregT : ∀ r, t.getReg r = v.getReg r := fun r => by
    rw [ht]; exact SymState.regsPreserved (clob := []) (by decide) v _ r List.not_mem_nil
  have hmemT : ∀ a, t.getMem a = v.getMem a := by rw [ht]; exact SymState.memEq_of_nil (by decide) v _
  have ht22 : t.getReg .x22 = BitVec.ofNat 64 (c + 1) := (hregT .x22).trans hv_22
  have htpc : t.pc = if c + 1 < 22 then 0x10d4 else 0x11d4 := by
    rw [ht]; unfold Result.toState; rw [SymState.toState_pc]
    simp only [chainBr.res, E.eval, CmpOp.eval, hv_22, hv_6]
    by_cases hlt : c + 1 < 22
    · rw [if_pos hlt, bne_iff_ne.mpr (ofNat64_ne (by omega) (by decide) (by omega))]; rfl
    · have heq : c + 1 = 22 := by omega
      rw [if_neg hlt, heq]; decide
  have ht25 : t.getReg .x25 = s.getReg .x25 ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (40 + c)) :=
    (hregT .x25).trans hv_25
  have hmemUT : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (0x418 + 16 * c) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410 + 16 * c) then nodeLo0 e else u.getMem a := fun a => by
    rw [hmemT a, hv]
    change (if a = (u.getReg .x22 <<< 4) + 1048#64 then u.getReg .x15
      else if a = (u.getReg .x22 <<< 4) + 1040#64 then u.getReg .x14 else u.getMem a) = _
    rw [hu22, slot_addr 1048 c, slot_addr 1040 c, u14, u15]
  have hmemUT_out : MemEqOutside [(0x410, 0x570)] u t := fun a ha => by
    have h0 := ha (0x410, 0x570) (by simp)
    rw [hmemUT, if_neg (fun heq => by rw [heq, bv_ofNat_toNat_small (by omega)] at h0; omega),
      if_neg (fun heq => by rw [heq, bv_ofNat_toNat_small (by omega)] at h0; omega)]
  have hmemST : MemEqOutside scratch s t :=
    MemEqOutside.trans (fun a _ => hmem12 a)
      ((MemEqOutside.grow umem (by decide)).trans (MemEqOutside.grow hmemUT_out (by decide)))
  have hregST : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := fun r hr => by
    rw [hregT r, regsWeaken hregV (by decide) r hr, regsWeaken ureg (by decide) r hr, regsWeaken hreg12 (by decide) r hr]
  have htabU : EndTable u leaf ends := by
    refine ⟨hu22, hu25, fun i hi => ?_⟩
    have hm1 : u.getMem (BitVec.ofNat 64 (0x410 + 16 * i)) = s.getMem (BitVec.ofNat 64 (0x410 + 16 * i)) :=
      (umem _ (fun rng hrng => by
        rw [bv_ofNat_toNat_small (by omega)]
        simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega)).trans (hmem12 _)
    have hm2 : u.getMem (BitVec.ofNat 64 (0x418 + 16 * i)) = s.getMem (BitVec.ofNat 64 (0x418 + 16 * i)) :=
      (umem _ (fun rng hrng => by
        rw [bv_ofNat_toNat_small (by omega)]
        simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> dsimp only <;> omega)).trans (hmem12 _)
    exact Prod.ext (hm1.trans (congrArg Prod.fst (tab.words i hi))) (hm2.trans (congrArg Prod.snd (tab.words i hi)))
  have hcoeffsT : CoeffsAt t a0 a1 a2 a3 := hcoeffs.of_memEq fun a h1 h2 =>
    (hmemUT_out a (by intro r hr; simp at hr; subst hr; right; omega)).trans
      ((umem a (by intro r hr; simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega)).trans (hmem12 a))
  refine (Run.done (e, none) (hsave.trans hbr)).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨htpc, lk.keep hregST hmemST, hcoeffsT,
    table_append e htabU hc ht22 (by rw [ht25, tab.mask, hu25]) hmemUT,
    rfl, (hregT .x31).trans ((hregV .x31 (by decide)).trans u31), hmemST⟩

private theorem chainsLoop (seed a0 a1 a2 a3 : BitVec 128) (leaf : Nat) (sp ret : Word) (hl : leaf < 512) :
    ∀ rem endsAcc s, endsAcc.length + rem = 22 →
      LeafFixed s seed leaf sp ret → CoeffsAt s a0 a1 a2 a3 →
      EndTable s leaf endsAcc.reverse →
      (0 < rem → s.pc = 0x10d4) → (rem = 0 → s.pc = 0x11d4 ∧ s.getReg .x31 = 148#64) →
      Run s (htLeafChainsM 3 0 leaf a0 a1 a2 a3 none rem endsAcc.length endsAcc [])
        (1110 * rem) (6650 * rem) (fun t res =>
          t.pc = 0x11d4 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf res.1 ∧
          res.1.length = 22 ∧ res.2 = [] ∧ t.getReg .x31 = 148#64 ∧ MemEqOutside scratch s t) := by
  intro rem
  induction rem with
  | zero =>
    intro endsAcc s hlen lk _ tab _ hz
    obtain ⟨hpc, hdiv⟩ := hz rfl
    simp only [htLeafChainsM]
    refine (Run.done (endsAcc.reverse, []) (Steps.refl s)).weaken (by omega) (by omega) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨hpc, lk, tab, by simp; omega, rfl, hdiv, fun _ _ => rfl⟩
  | succ rem ih =>
    intro endsAcc s hlen lk hcoeffs tab hpos _
    rw [htLeafChainsM]
    have hpc : s.pc = 0x10d4 := hpos (by omega)
    have hrevLen : endsAcc.reverse.length = endsAcc.length := List.length_reverse
    have hstep := oneChainRun lk hcoeffs tab hl (by omega) hpc
    rw [hrevLen] at hstep
    refine (hstep.bind (k' := 1110 * rem) (c' := 6650 * rem) fun u res hu => ?_).weaken
      (by omega) (by omega) (fun _ _ h => h)
    rcases res with ⟨e, m⟩
    obtain ⟨upc, ulk, ucoeffs, utab, rfl, udiv, umem⟩ := hu
    dsimp only
    have hrev : (e :: endsAcc).reverse = endsAcc.reverse ++ [e] := by simp
    rw [← hrev] at utab
    have hnext := ih (e :: endsAcc) u (by simp; omega) ulk ucoeffs utab
      (fun hrem => by simpa [show endsAcc.length + 1 < 22 by omega] using upc)
      (fun hrem => ⟨by simpa [show ¬(endsAcc.length + 1 < 22) by omega] using upc, udiv⟩)
    simpa [List.length_cons] using hnext.weaken le_rfl le_rfl fun t r ht =>
      ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, umem.trans ht.2.2.2.2.2.2⟩

/-! ### Leaf Compression (`activeLeaf` & `padLeaf`) and `TreePost` -/

private theorem leafPacketHeader (leaf : Nat) (ends : List Node) (hl : leaf < 512)
    (h1 : ends.length ≤ 22) :
    packedLeafHeader leaf ends = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
  have hm : hiMaskOf ends < 2 ^ 22 := lt_of_lt_of_le (hiMaskOf_lt_pow ends) (Nat.pow_le_pow_right (by decide) h1)
  have hlo : (leafHdr leaf ||| 256#64).toNat = 0x3100 + leaf * 2 ^ 16 := by
    unfold leafHdr
    rw [BitVec.or_comm _ 256#64, ← BitVec.or_assoc, show (256#64 ||| 0x3000#64 : Word) = 0x3100#64 by decide,
      bv_or_shift_eq_add (by decide) (by decide) (by omega), bv_ofNat_toNat_small (by omega)]
  unfold packedLeafHeader packedLeafMask
  rw [BitVec.or_comm]
  have h2 : leafHdr leaf ||| 256#64 = BitVec.ofNat 64 (0x3100 + leaf * 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq; rw [hlo, bv_ofNat_toNat_small (by omega)]
  rw [h2, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  simp [packHdr0, TAG_CIRCUIT, KIND_WOTS_LEAF, Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt (by omega : hiMaskOf ends < 16777216)]

private def firstLeafIndex (h b : Nat) : Nat := b * 2 ^ h
private def lastLeafIndex (h b : Nat) : Nat := (b + 1) * 2 ^ h - 1

private structure TreePost (s t : MachineState) (seed : BitVec 128) (h b : Nat)
    (sp ret : Word) (raw : BitVec 256) : Prop where
  pc : t.pc = ret
  stack : t.getReg .x2 = sp
  height : t.getReg .x18 = BitVec.ofNat 64 h
  index : t.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h b)
  node0 : t.getReg .x14 = nodeLo0 (merkleNodeOf raw)
  node1 : t.getReg .x15 = nodeLo1 (merkleNodeOf raw)
  raw0 : t.getReg .x14 = raw.extractLsb' 0 64
  raw1 : t.getReg .x28 = raw.extractLsb' 64 64
  env : Env t seed
  divisor : t.getReg .x31 = 148#64
  frame : ∀ a : Word, sp.toNat ≤ a.toNat → t.getMem a = s.getMem a

private theorem scratch_below (sp : Word) (hsp : 0x4000 ≤ sp.toNat) (a : Word) (ha : sp.toNat ≤ a.toNat) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  intro e he
  simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (right; dsimp only; omega)

private theorem leafFinish {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (lk : LeafFixed s seed leaf sp ret) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (pc : t.pc = 0x11e4) (dst : t.getReg .x12 = 0x3200#64) (raw : BitVec 256) (hout : ResponseAt t raw)
    (div : t.getReg .x31 = 148#64) (frame : MemEqOutside scratch s t)
    (g : t.getReg .x3 = 0x3000#64) (svc : t.getReg .x5 = 0#64) (spEq : t.getReg .x2 = sp)
    (hEq : t.getReg .x18 = 0#64) (idxEq : t.getReg .x19 = BitVec.ofNat 64 leaf) (raEq : t.getReg .x1 = ret) :
    Run t (pure raw) 8 11 (fun z a => TreePost s z seed 0 leaf sp ret a) := by
  obtain ⟨retSteps, n0, n1, r0, r1, pframe⟩ := pureReturn t raw pc dst hout div
  let u := (pack.res.toState t).setPC ((pack.res.toState t).getReg .x1 &&& ~~~1#64)
  have hm : MemEqOutside scratch s u := frame.trans pframe
  refine (Run.done raw retSteps).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨by change t.getReg .x1 &&& ~~~1#64 = ret; rw [raEq, pack_return ret retAl],
    spEq, hEq, by change t.getReg .x19 = _; simpa [lastLeafIndex] using idxEq, n0, n1, r0, r1,
    lk.env.keep (g.trans lk.env.gp.symm) (svc.trans lk.env.service.symm) rfl rfl hm,
    div, fun a ha => hm a (scratch_below sp spMin a ha)⟩

private theorem endpointWord_of_lt {ends : List Node} (j : Nat) (h : j / 2 < ends.length) :
    nodesPayloadWord ends j =
      if j % 2 = 0 then nodeLo0 ends[j / 2] else nodeLo1 ends[j / 2] := by
  simp only [nodesPayloadWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem endpointWord_of_le {ends : List Node} (j : Nat) (h : ends.length ≤ j / 2) :
    nodesPayloadWord ends j = 0#64 := by
  simp only [nodesPayloadWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]
  rfl

private theorem leafHash {s call : MachineState} {seed : BitVec 128} {leaf kPrep : Nat} {sp ret : Word}
    {ends : List Node} {src : Word}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 512) (h1 : ends.length ≤ 22)
    (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (prepSteps : Steps image s kPrep kPrep call)
    (hfCall : fetch image call = some (.base .ECALL))
    (hcall5 : call.getReg .x5 = 0#64) (hcall10 : call.getReg .x10 = src)
    (hcall11 : call.getReg .x11 = 384#64) (hcall12 : call.getReg .x12 = 0x3200#64)
    (hcall3 : call.getReg .x3 = 0x3000#64) (hcall2 : call.getReg .x2 = sp)
    (hcall18 : call.getReg .x18 = 0#64) (hcall19 : call.getReg .x19 = BitVec.ofNat 64 leaf)
    (hcall1 : call.getReg .x1 = ret) (hcall31 : call.getReg .x31 = 148#64)
    (hcallPc : call.pc = 0x11e0)
    (asrc : src = 0x400#64 ∨ src = 0x31f0#64)
    (hhdr : call.getMem src = packedLeafHeader leaf ends)
    (hzero8 : call.getMem (src + 8#64) = 0#64)
    (data : ∀ j < 46, call.getMem (src + BitVec.ofNat 64 (16 + 8 * j)) = nodesPayloadWord ends j)
    (frame0 : MemEqOutside scratch s call) :
    Run s (hQuery (wireWotsLeaf 3 0 leaf ends)) (kPrep + 9) (kPrep + 791)
      (fun z raw => TreePost s z seed 0 leaf sp ret raw) := by
  have valid : hashArgumentsValid call = true :=
    hashArgumentsValid_of call src 0x3200 6 hcall10 hcall11 hcall12 (by decide)
      (by rcases asrc with rfl | rfl <;> decide) (by rcases asrc with rfl | rfl <;> decide)
      (by decide) (by decide)
  have packet : hashInput call = wireWotsLeaf 3 0 leaf ends := by
    unfold wireWotsLeaf wireCircuit
    apply hashInput_eq_mkQuery call src 6 (by decide) _ hcall10 hcall11
      (by rcases asrc with rfl | rfl <;> decide) (by rcases asrc with rfl | rfl <;> decide)
    intro j hj
    match j with
    | 0 => simpa [BitVec.add_zero] using hhdr.trans (leafPacketHeader leaf ends hl h1)
    | 1 => exact hzero8
    | j + 2 =>
      have hj' : j < 46 := by omega
      simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, ↓reduceIte,
        show j + 2 ≠ 1 by omega, Nat.add_sub_cancel]
      simpa only [show 8 * (j + 2) = 16 + 8 * j by omega] using data j hj'
  have callHash := Run.hash hfCall hcall5 valid packet
  have tail (u : MachineState) (ans : BitVec 256) (hu : u = writeHash call ans) :
      Run u (pure ans) 8 11 (fun z raw => TreePost s z seed 0 leaf sp ret raw) := by
    subst u
    have hframe : MemEqOutside scratch s (writeHash call ans) :=
      frame0.trans (MemEqOutside.grow (hashFrame call ans 0x3200 hcall12 (by decide)) (by decide))
    exact leafFinish (t := writeHash call ans) lk retAl spMin
      (by change call.pc + 4#64 = _; rw [hcallPc]; decide)
      hcall12 ans (houtFromHash call ans hcall12) hcall31 hframe hcall3 hcall5 hcall2 hcall18 hcall19 hcall1
  have combined := (Run.pre prepSteps (callHash.bind tail)).weaken (k' := kPrep + 9) (c' := kPrep + 791)
    (by omega) (by change kPrep + (130 * 6 + 11) ≤ kPrep + 791; omega) (fun _ _ h => h)
  simpa only [bind_pure] using combined

private theorem activeLeaf {s : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 422)
    (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (hpc : s.pc = 0x10ac) (ht1 : s.getReg .x6 = leafHdr leaf ||| 1#64)
    (hs9 : s.getReg .x25 = packedLeafHeader leaf []) (hmem0 : s.getMem 0#64 = leafHdr leaf ||| 1#64) :
    Run s (do let (raw, _) ← htLeafM seed 3 0 leaf none; pure raw) 24900 149000
      (fun z raw => TreePost s z seed 0 leaf sp ret raw) := by
  -- 1. PRF0 -> 0x3040
  let c0 := prf0Prep.res.toState s
  have hprep0 : Steps image s 2 2 c0 := path_steps prf0Prep trivial (gp_entry lk.env hpc)
  have hval0 : hashArgumentsValid c0 = true :=
    hashArgumentsValid_of c0 0#64 0x3040#64 1 rfl lk.env.requestLen rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq0 : hashInput c0 = wirePrfHt 3 0 leaf 0 seed := by
    unfold wirePrfHt
    apply hashInput_eq_mkQuery c0 0#64 1 (by decide) _ rfl lk.env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · exact hmem0.trans (prf0Hdr leaf (by omega))
    · exact lk.env.clean 8 (by decide)
    · exact lk.env.seed0
    · exact lk.env.seed1
    · exact lk.env.clean 32 (by decide)
    · exact lk.env.clean 40 (by decide)
    · exact lk.env.clean 48 (by decide)
    · exact lk.env.clean 56 (by decide)
  have hrun0 := Run.pre hprep0 (Run.hash (path_ecall prf0Prep trivial rfl) lk.env.service hval0 hq0)
  unfold htLeafM htLeafPairsM
  simp only [bind_assoc, pure_bind]
  refine (hrun0.bind (k' := 24800) (c' := 148000) fun u0 p0 hu0 => ?_).weaken
    (by decide) (by change 2 + (130 * 1 + 148000) ≤ 149000; decide) (fun _ _ h => h)
  subst u0
  let u0 := writeHash c0 p0
  have hu0m : MemEqOutside [(0x3040, 0x3060)] s u0 := hashFrame c0 p0 0x3040 rfl (by decide)
  have hu0gp : u0.getReg .x3 = 0x3000#64 := rfl
  -- 2. PRF1 -> 0x3060
  let c1 := prf1Prep.res.toState u0
  have hprep1 : Steps image u0 4 4 c1 := path_steps prf1Prep trivial (pin_entry (entry u0 rfl) hu0gp)
  have hc1m : MemEqOutside [(0, 8)] u0 c1 := staticFrame prf1Prep.res u0 [(0, 8)] (by decide)
  have hval1 : hashArgumentsValid c1 = true :=
    hashArgumentsValid_of c1 0#64 0x3060#64 1 rfl lk.env.requestLen rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq1 : hashInput c1 = wirePrfHt 3 0 leaf 1 seed := by
    unfold wirePrfHt
    apply hashInput_eq_mkQuery c1 0#64 1 (by decide) _ rfl lk.env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · change (s.getReg .x6 ||| 0x10000000#64) = _; rw [ht1]; exact prf1Hdr leaf (by omega)
    · exact (hc1m 8 (by decide)).trans ((hu0m 8 (by decide)).trans (lk.env.clean 8 (by decide)))
    · exact (hc1m 16 (by decide)).trans ((hu0m 16 (by decide)).trans lk.env.seed0)
    · exact (hc1m 24 (by decide)).trans ((hu0m 24 (by decide)).trans lk.env.seed1)
    · exact (hc1m 32 (by decide)).trans ((hu0m 32 (by decide)).trans (lk.env.clean 32 (by decide)))
    · exact (hc1m 40 (by decide)).trans ((hu0m 40 (by decide)).trans (lk.env.clean 40 (by decide)))
    · exact (hc1m 48 (by decide)).trans ((hu0m 48 (by decide)).trans (lk.env.clean 48 (by decide)))
    · exact (hc1m 56 (by decide)).trans ((hu0m 56 (by decide)).trans (lk.env.clean 56 (by decide)))
  have hrun1 := Run.pre hprep1 (Run.hash (path_ecall prf1Prep trivial rfl) lk.env.service hval1 hq1)
  refine (hrun1.bind (k' := 24600) (c' := 147200) fun u1 p1 hu1 => ?_).weaken
    (by decide) (by change 4 + (130 * 1 + 147200) ≤ 148000; decide) (fun _ _ h => h)
  subst u1
  let u1 := writeHash c1 p1
  have hu1m : MemEqOutside [(0x3060, 0x3080)] c1 u1 := hashFrame c1 p1 0x3060 rfl (by decide)
  let sC := prfDone.res.toState u1
  have hdone : Steps image u1 2 2 sC := path_steps prfDone trivial (pin_entry (entry u1 rfl) hu0gp)
  have hmemC : MemEqOutside scratch s sC :=
    (MemEqOutside.grow hu0m (by decide)).trans
      ((MemEqOutside.grow hc1m (by decide)).trans (MemEqOutside.grow hu1m (by decide)))
  have hlkC : LeafFixed sC seed leaf sp ret :=
    lk.keep (fun r hr => by cases r <;> first | rfl | exact lk.env.gp.symm | exact lk.env.response.symm | exact absurd (by decide) hr) hmemC
  have hw0 := writeHash_getMem_words c0 p0
  have hw1 := writeHash_getMem_words c1 p1
  have hcoeffs : CoeffsAt sC (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
      (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) := by
    have hkeep0 : ∀ a : Word, 0x3040 ≤ a.toNat → a.toNat < 0x3060 → sC.getMem a = u0.getMem a := fun a h1 h2 =>
      (hu1m a (by intro r hr; simp at hr; subst hr; left; omega)).trans
        (hc1m a (by intro r hr; simp at hr; subst hr; right; omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkeep0 0x3040 (by decide) (by decide)]; exact hw0.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega])
    · rw [hkeep0 0x3048 (by decide) (by decide)]; exact hw0.2.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 64 + i < 128 by omega])
    · rw [hkeep0 0x3050 (by decide) (by decide)]; exact hw0.2.2.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega])
    · rw [hkeep0 0x3058 (by decide) (by decide)]; exact hw0.2.2.2.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega])
    · exact hw1.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega])
    · exact hw1.2.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 64 + i < 128 by omega])
    · exact hw1.2.2.1.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 128 by omega])
    · exact hw1.2.2.2.trans (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega])
  have htab0 : EndTable sC leaf [] := ⟨rfl, hs9, by simp⟩
  have hchains := chainsLoop seed (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
    (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) leaf sp ret (by omega) 22 [] sC rfl
    hlkC hcoeffs htab0 (fun _ => rfl) (by intro h; omega)
  -- 3. 22 chains + WOTS leaf hash
  refine (Run.pre hdone (hchains.bind (k' := 12) (c' := 794) fun uC res huC => ?_)).weaken
    (by decide) (by decide) (fun _ _ h => h)
  rcases res with ⟨ends, mids⟩
  obtain ⟨uCpc, uClk, uCtab, uClen, rfl, uCdiv, uCmem⟩ := huC
  dsimp only at uCtab uClen
  let callL := activeLeafPrep.res.toState uC
  have hprepL : Steps image uC 3 3 callL := path_steps activeLeafPrep trivial (entry uC uCpc)
  have hframeL : MemEqOutside scratch uC callL := staticFrame activeLeafPrep.res uC scratch (by decide)
  have hdata (j : Nat) (hj : j < 46) : callL.getMem (0x400#64 + BitVec.ofNat 64 (16 + 8 * j)) = nodesPayloadWord ends j := by
    have hneq : (0x400#64 + BitVec.ofNat 64 (16 + 8 * j)) ≠ 0x400#64 := by
      rw [bv_ofNat_add]; exact ofNat64_ne (by omega) (by decide) (by omega)
    have hmemEq : callL.getMem (0x400#64 + BitVec.ofNat 64 (16 + 8 * j)) = uC.getMem (0x400#64 + BitVec.ofNat 64 (16 + 8 * j)) := by
      change (if _ = 0x400#64 then _ else _) = _; rw [if_neg hneq]; rfl
    rw [hmemEq]
    by_cases h44 : j < 44
    · have ii : j / 2 < ends.length := by omega
      rw [endpointWord_of_lt j ii]
      have m := uCtab.words (j / 2) ii
      change (uC.getMem _, uC.getMem _) = _ at m
      rw [bv_ofNat_add]
      by_cases even : j % 2 = 0
      · rw [if_pos even, show 0x400 + (16 + 8 * j) = 0x410 + 16 * (j / 2) by omega]
        exact congrArg Prod.fst m
      · rw [if_neg even, show 0x400 + (16 + 8 * j) = 0x418 + 16 * (j / 2) by omega]
        exact congrArg Prod.snd m
    · rw [endpointWord_of_le j (by omega)]
      have jv : j = 44 ∨ j = 45 := by omega
      rcases jv with rfl | rfl <;> exact uClk.env.clean _ (by decide)
  have hleafH := leafHash (src := 0x400#64) uClk (by omega) (by omega) retAl spMin hprepL
    (path_ecall activeLeafPrep trivial rfl) uClk.env.service rfl rfl uClk.env.response uClk.env.gp
    uClk.stack uClk.height uClk.index uClk.ret uCdiv rfl (Or.inl rfl)
    (by change uC.getReg .x25 = _; exact uCtab.mask)
    (by change (if (0x408#64 : Word) = 0x400#64 then uC.getReg .x25 else uC.getMem 0x408#64) = 0#64
        rw [if_neg (by decide)]; exact uClk.env.clean 0x408 (by decide))
    hdata hframeL
  exact hleafH.weaken (by decide) (by decide) fun z raw hz =>
    { hz with frame := fun a ha => (hz.frame a ha).trans ((hmemC.trans uCmem) a (scratch_below sp spMin a ha)) }

private theorem padLeaf {s : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 512)
    (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (hpc : s.pc = 0x1204) (hs9 : s.getReg .x25 = packedLeafHeader leaf [])
    (hmem0 : s.getMem 0#64 = leafHdr leaf ||| 1#64) (div : s.getReg .x31 = 148#64) :
    Run s (htPadLeafM seed 3 0 leaf) 20 940 (fun z raw => TreePost s z seed 0 leaf sp ret raw) := by
  let c0 := padPrfPrep.res.toState s
  have hprep0 : Steps image s 1 1 c0 := path_steps padPrfPrep trivial (entry s hpc)
  have hval0 : hashArgumentsValid c0 = true :=
    hashArgumentsValid_of c0 0#64 0x3200#64 1 rfl lk.env.requestLen lk.env.response
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq0 : hashInput c0 = wirePrfHt 3 0 leaf 0 seed := by
    unfold wirePrfHt
    apply hashInput_eq_mkQuery c0 0#64 1 (by decide) _ rfl lk.env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · exact hmem0.trans (prf0Hdr leaf hl)
    · exact lk.env.clean 8 (by decide)
    · exact lk.env.seed0
    · exact lk.env.seed1
    · exact lk.env.clean 32 (by decide)
    · exact lk.env.clean 40 (by decide)
    · exact lk.env.clean 48 (by decide)
    · exact lk.env.clean 56 (by decide)
  unfold htPadLeafM
  have hrun0 := Run.pre hprep0 (Run.hash (path_ecall padPrfPrep trivial rfl) lk.env.service hval0 hq0)
  refine (hrun0.bind (k' := 13) (c' := 795) fun u ans hu => ?_).weaken
    (by decide) (by change 1 + (130 * 1 + 795) ≤ 940; decide) (fun _ _ h => h)
  subst u
  let u := writeHash c0 ans
  have hm0 : MemEqOutside scratch s u :=
    MemEqOutside.grow (hashFrame c0 ans 0x3200 lk.env.response (by decide)) (by decide)
  have hu_lk : LeafFixed u seed leaf sp ret :=
    lk.keep (fun r hr => by cases r <;> first | rfl | exact absurd (by decide) hr) hm0
  let callL := padLeafPrep.res.toState u
  have hprepL : Steps image u 4 4 callL := path_steps padLeafPrep trivial (pin_entry (entry u rfl) lk.env.response)
  have hframeL : MemEqOutside scratch u callL := staticFrame padLeafPrep.res u scratch (by decide)
  let ends := [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)]
  have hdata (j : Nat) (hj : j < 46) : callL.getMem (0x31f0#64 + BitVec.ofNat 64 (16 + 8 * j)) = nodesPayloadWord ends j := by
    have hneq : (0x31f0#64 + BitVec.ofNat 64 (16 + 8 * j)) ≠ 0x31f0#64 := by
      rw [bv_ofNat_add]; exact ofNat64_ne (by omega) (by decide) (by omega)
    have hmemEq : callL.getMem (0x31f0#64 + BitVec.ofNat 64 (16 + 8 * j)) = u.getMem (0x31f0#64 + BitVec.ofNat 64 (16 + 8 * j)) := by
      change (if _ = 0x31f0#64 then _ else _) = _; rw [if_neg hneq]; rfl
    rw [hmemEq]
    have hw := houtFromHash c0 ans lk.env.response
    by_cases h4 : j < 4
    · interval_cases j
      · exact hw.1.trans (nodeLo0_seedNode_lo _).symm
      · exact hw.2.1.trans (nodeLo1_seedNode_lo _).symm
      · exact hw.2.2.1.trans (nodeLo0_seedNode_hi _).symm
      · exact hw.2.2.2.trans (nodeLo1_seedNode_hi _).symm
    · rw [endpointWord_of_le j (by change 2 ≤ _; omega)]
      apply hu_lk.env.clean
      simp only [zeros, List.mem_append, List.mem_map, List.mem_range]
      right
      refine ⟨j - 4, by omega, ?_⟩
      rw [bv_ofNat_add]; congr 1; omega
  have hhdr : callL.getMem 0x31f0#64 = packedLeafHeader leaf ends := by
    change s.getReg .x25 = _
    have same : packedLeafHeader leaf ends = packedLeafHeader leaf [] := by
      unfold packedLeafHeader packedLeafMask; rw [hiMaskOf_pad2]; rfl
    exact hs9.trans same.symm
  have hleafH := leafHash (src := 0x31f0#64) hu_lk hl (show ends.length ≤ 22 by change 2 ≤ 22; decide) retAl spMin hprepL
    (path_ecall padLeafPrep trivial rfl) hu_lk.env.service rfl rfl rfl hu_lk.env.gp
    hu_lk.stack hu_lk.height hu_lk.index hu_lk.ret div rfl (Or.inr rfl) hhdr
    (by change (if (0x31f8#64 : Word) = 0x31f0#64 then u.getReg .x25 else u.getMem 0x31f8#64) = 0#64
        rw [if_neg (by decide)]; exact hu_lk.env.clean 0x31f8 (by decide))
    hdata hframeL
  exact hleafH.weaken (by decide) (by decide) fun z raw hz =>
    { hz with frame := fun a ha => (hz.frame a ha).trans (hm0 a (scratch_below sp spMin a ha)) }

private theorem leafRun {s : MachineState} {seed : BitVec 128} {b : Nat} {sp ret : Word}
    (env : Env s seed) (pc : s.pc = 0x1090) (stack : s.getReg .x2 = sp)
    (height : s.getReg .x18 = 0#64) (index : s.getReg .x19 = BitVec.ofNat 64 b)
    (ra : s.getReg .x1 = ret) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (bound : b < 512) (div : 0 < b → s.getReg .x31 = 148#64) :
    Run s (treehashM seed 0 b) 25000 150000 (fun z raw => TreePost s z seed 0 b sp ret raw) := by
  let t1 := leafInit.res.toState s
  have h1 : Steps image s 6 6 t1 := path_steps leafInit trivial (gp_entry env pc)
  let t2 := leafBranch.res.toState t1
  have h2 : Steps image t1 1 1 t2 := block_steps leafBranch (atPC _ 42 rfl (by decide)) trivial (entry t1 rfl)
  have hm0 : MemEqOutside scratch s t2 := staticFrame leafInit.res s scratch (by decide)
  have ht2hdr : t2.getReg .x24 = leafHdr b := by
    change (s.getReg .x19 <<< 16) ||| 0x3000#64 = _; rw [index, BitVec.or_comm]
  have ht2s9 : t2.getReg .x25 = packedLeafHeader b [] := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 256#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
    simp [packedLeafHeader, packedLeafMask, hiMaskOf, leafHdr]
  have ht2t1 : t2.getReg .x6 = leafHdr b ||| 1#64 := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 1#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
  have ht2m0 : t2.getMem 0#64 = leafHdr b ||| 1#64 := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 1#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
  have hlk : LeafFixed t2 seed b sp ret :=
    ⟨env.keep env.gp.symm rfl env.response env.requestLen hm0, stack, height, index, ra, ht2hdr⟩
  have hbr : t2.pc = if b < 422 then 0x10ac else 0x1204 := by
    change (if !(BitVec.ult (s.getReg .x19) 422#64) then (0x1204 : Word) else 0x10ac) = _
    rw [index, wordUlt (by omega) (by decide)]
    by_cases act : b < 422 <;> simp [act]
  simp only [treehashM, show htN 3 = 422 from rfl]
  by_cases act : b < 422
  · rw [if_pos act]
    have run := activeLeaf hlk act retAl spMin (by simpa [act] using hbr) ht2t1 ht2s9 ht2m0
    exact (Run.pre (h1.trans h2) run).weaken (by decide) (by decide) fun z raw hz =>
      { hz with frame := fun a ha => (hz.frame a ha).trans (hm0 a (scratch_below sp spMin a ha)) }
  · rw [if_neg act]
    have run := padLeaf hlk bound retAl spMin (by simpa [act] using hbr) ht2s9 ht2m0 (div (by omega))
    exact (Run.pre (h1.trans h2) run).weaken (by decide) (by decide) fun z raw hz =>
      { hz with frame := fun a ha => (hz.frame a ha).trans (hm0 a (scratch_below sp spMin a ha)) }

/-! ### Recursive Depth-First Treehash (`tree` at `0x1028`, `h = 0..9`) -/

private structure Stack (sp : Word) (h : Nat) : Prop where
  lower : 0x4000 + 24 * h ≤ sp.toNat
  upper : sp.toNat ≤ MEMORY_BYTES
  aligned : sp.toNat % 8 = 0

private abbrev childStack (sp : Word) : Word := sp + (-24 : Word)

private theorem childStack_toNat {sp : Word} {h : Nat} (stk : Stack sp (h + 1)) :
    (childStack sp).toNat = sp.toNat - 24 := by
  have hi := stk.upper
  have lo := stk.lower
  unfold MEMORY_BYTES at hi
  rw [BitVec.toNat_add, show (-24 : Word).toNat = 2 ^ 64 - 24 by decide]
  omega

private theorem Stack.child {sp : Word} {h : Nat} (stk : Stack sp (h + 1)) : Stack (childStack sp) h := by
  have := childStack_toNat stk
  have := stk.lower; have := stk.upper; have := stk.aligned
  exact ⟨by omega, by omega, by omega⟩

private theorem slotAccess {sp : Word} {h offset : Nat} (stk : Stack sp (h + 1))
    (ho : offset = 0 ∨ offset = 8 ∨ offset = 16) :
    accessValid (childStack sp + BitVec.ofNat 64 offset) 8 = true := by
  have c := childStack_toNat stk
  have hi := stk.upper; have al := stk.aligned
  unfold MEMORY_BYTES at hi
  have addr : (childStack sp + BitVec.ofNat 64 offset).toNat = sp.toNat - 24 + offset := by
    rw [BitVec.toNat_add, c, bv_ofNat_toNat_small (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact accessValid_of_nat _ 8 (by rw [addr]; unfold MEMORY_BYTES; omega) (by rw [addr]; omega)

private theorem imm_24 (sp : Word) : childStack sp + 24#64 = sp := by
  rw [BitVec.add_assoc]; simp

private theorem boundedChild {h b : Nat} (bound : (b + 1) * 2 ^ (h + 1) ≤ 512) :
    (2 * b + 1) * 2 ^ h ≤ 512 ∧ (2 * b + 1 + 1) * 2 ^ h ≤ 512 := by
  rw [Nat.pow_succ] at bound
  have h1 : (2 * b + 1 + 1) * 2 ^ h = (b + 1) * (2 ^ h * 2) := by ring
  have h2 : (2 * b + 1) * 2 ^ h ≤ (2 * b + 1 + 1) * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem nodeIndexBound (h b : Nat) (bound : (b + 1) * 2 ^ h ≤ 512) : b < 512 := by
  have p : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h1 : b + 1 ≤ (b + 1) * 2 ^ h := by simpa using Nat.mul_le_mul_left (b + 1) p
  omega

private theorem leftIndex (h b : Nat) :
    firstLeafIndex (h + 1) b = firstLeafIndex h (2 * b) := by
  unfold firstLeafIndex; rw [Nat.pow_succ]; ring

private theorem rightIndex (h b : Nat) :
    BitVec.ofNat 64 (lastLeafIndex h (2 * b)) + 1#64 = BitVec.ofNat 64 (firstLeafIndex h (2 * b + 1)) := by
  unfold firstLeafIndex lastLeafIndex
  have p : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have hmul : (2 * b + 1) * 2 ^ h = 2 * b * 2 ^ h + 2 ^ h := by ring
  rw [bv_ofNat_add]; congr 1; omega

private theorem rightLastLeaf (h b : Nat) :
    lastLeafIndex h (2 * b + 1) = lastLeafIndex (h + 1) b := by
  unfold lastLeafIndex; congr 1; rw [Nat.pow_succ]; ring

private theorem parentIndex (h b : Nat) (bound : (b + 1) * 2 ^ (h + 1) ≤ 512) :
    BitVec.ofNat 64 (lastLeafIndex (h + 1) b) >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64) =
      BitVec.ofNat 64 b := by
  have p : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow (h + 1) 2 (by decide)
  have hl : lastLeafIndex (h + 1) b < 512 := by unfold lastLeafIndex; omega
  have hb : b < 512 := nodeIndexBound (h + 1) b bound
  have hh : h + 1 < 64 := by
    by_contra ge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 10 ≤ h + 1 by omega)
    have : 1024 ≤ (b + 1) * 2 ^ (h + 1) := le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega),
    bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt hh, Nat.shiftRight_eq_div_pow]
  have hmul : (b + 1) * 2 ^ (h + 1) = 2 ^ (h + 1) + 2 ^ (h + 1) * b := by ring
  have eq : lastLeafIndex (h + 1) b = (2 ^ (h + 1) - 1) + 2 ^ (h + 1) * b := by unfold lastLeafIndex; omega
  rw [eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem frameFromBeforePush {s t : MachineState} {sp : Word} {h : Nat}
    (stk : Stack sp (h + 1)) (hframe : ∀ a : Word, a ≠ childStack sp → t.getMem a = s.getMem a)
    (a : Word) (ha : sp.toNat ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply hframe
  intro e
  have hc := childStack_toNat stk
  have hlo := stk.lower
  rw [e, hc] at ha; omega

private theorem frameFromBeforePair {s t : MachineState} {sp : Word} {h : Nat}
    (stk : Stack sp (h + 1))
    (hframe : ∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → t.getMem a = s.getMem a)
    (a : Word) (ha : sp.toNat ≤ a.toNat) : t.getMem a = s.getMem a := by
  have c := childStack_toNat stk
  have lo := stk.lower; have hi := stk.upper
  unfold MEMORY_BYTES at hi
  apply hframe <;> intro e
  · rw [e, BitVec.toNat_add, c] at ha
    change sp.toNat ≤ (sp.toNat - 24 + 8) % 2 ^ 64 at ha
    rw [Nat.mod_eq_of_lt (by omega)] at ha; omega
  · rw [e, BitVec.toNat_add, c] at ha
    change sp.toNat ≤ (sp.toNat - 24 + 16) % 2 ^ 64 at ha
    rw [Nat.mod_eq_of_lt (by omega)] at ha; omega

private theorem childFrameWord {sp : Word} {h n : Nat} (stk : Stack sp (h + 1)) (hn : n ≤ 16) :
    (childStack sp + BitVec.ofNat 64 n).toNat = sp.toNat - 24 + n := by
  have c := childStack_toNat stk
  have hi := stk.upper; unfold MEMORY_BYTES at hi
  rw [BitVec.toNat_add, c, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem childFrame8 {sp : Word} {h : Nat} (stk : Stack sp (h + 1)) :
    (childStack sp + 8).toNat = sp.toNat - 24 + 8 :=
  childFrameWord stk (n := 8) (by decide)

private theorem childFrame16 {sp : Word} {h : Nat} (stk : Stack sp (h + 1)) :
    (childStack sp + 16).toNat = sp.toNat - 24 + 16 :=
  childFrameWord stk (n := 16) (by decide)

private theorem treeMerge {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h + 1 ≤ 9) (bound : (b + 1) * 2 ^ (h + 1) ≤ 512) (stk : Stack sp (h + 1))
    (retAl : ret.toNat % 4 = 0)
    (pc : s.pc = 0x104c) (spReg : s.getReg .x2 = childStack sp)
    (height : s.getReg .x18 = BitVec.ofNat 64 h)
    (idx : s.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex (h + 1) b))
    (env : Env s seed) (div : s.getReg .x31 = 148#64)
    (rawL rawR : BitVec 256)
    (savedRA : s.getMem (childStack sp) = ret)
    (saved0 : s.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf rawL))
    (saved1 : s.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf rawL))
    (r0 : s.getReg .x14 = nodeLo0 (merkleNodeOf rawR))
    (r1 : s.getReg .x15 = nodeLo1 (merkleNodeOf rawR)) :
    Run s (hQuery (wireH 3 0 b h (merkleNodeOf rawL) (merkleNodeOf rawR))) 26 160
      (fun z raw => TreePost s z seed (h + 1) b sp ret raw) := by
  let call := merge.res.toState s
  have obl : merge.res.obligs s := by
    simp only [Result.obligs, merge.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, spReg]
    refine ⟨?_, ?_, ?_⟩
    · exact slotAccess stk (offset := 16) (by decide)
    · exact slotAccess stk (offset := 8) (by decide)
    · simpa only [BitVec.add_zero] using slotAccess stk (offset := 0) (by decide)
  have prep : Steps image s 17 17 call := path_steps merge obl (gp_entry env pc)
  have h18 : call.getReg .x18 = BitVec.ofNat 64 (h + 1) := by
    change s.getReg .x18 + 1#64 = _; rw [height, bv_ofNat_add]
  have hsp : call.getReg .x2 = sp := by
    change s.getReg .x2 + 24#64 = _; rw [spReg, imm_24]
  have hra : call.getReg .x1 = ret := by
    change s.getMem (s.getReg .x2) = _; rw [spReg, savedRA]
  have hhdr : call.getMem 0x3600 = packHdr0 TAG_CIRCUIT KIND_H_HT 3 b h 0 0 := by
    change (((s.getReg .x19 >>> ((s.getReg .x18 + 1#64).toNat % 64)) <<< 16) ||| s.getReg .x12) |||
      (s.getReg .x18 <<< 28) = _
    have hs18 : s.getReg .x18 + 1#64 = BitVec.ofNat 64 (h + 1) := h18
    rw [idx, hs18, parentIndex h b bound, env.response, height]
    exact mergeHdr b h (nodeIndexBound (h + 1) b bound) (by omega)
  have packet : hashInput call = wireH 3 0 b h (merkleNodeOf rawL) (merkleNodeOf rawR) := by
    unfold wireH wireCircuit
    rw [hiMaskOf_eq_zero _ (by simp [merkle_hi_zero])]
    apply hashInput_eq_mkQuery call 0x3600 1 (by decide) _ rfl env.requestLen (by decide) (by decide)
    intro j hj
    interval_cases j
    · exact hhdr
    · exact env.clean 0x3608 (by decide)
    · change s.getMem (s.getReg .x2 + 8) = _; rw [spReg, saved0]; rfl
    · change s.getMem (s.getReg .x2 + 16) = _; rw [spReg, saved1]; rfl
    · exact r0
    · exact r1
    · exact env.clean 0x3630 (by decide)
    · exact env.clean 0x3638 (by decide)
  have valid : hashArgumentsValid call = true :=
    hashArgumentsValid_of call 0x3600 0x3200 1 rfl env.requestLen env.response
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have frame0 : MemEqOutside scratch s call := staticFrame merge.res s scratch (by decide)
  have callHash := Run.hash (path_ecall merge obl rfl) env.service valid packet
  have tail (u : MachineState) (ans : BitVec 256) (hu : u = writeHash call ans) :
      Run u (pure ans) 8 11 (fun z raw => TreePost s z seed (h + 1) b sp ret raw) := by
    subst u
    let u := writeHash call ans
    obtain ⟨retSteps, n0, n1, rr0, rr1, pframe⟩ :=
      pureReturn u ans rfl env.response (houtFromHash call ans env.response) div
    let z := (pack.res.toState u).setPC ((pack.res.toState u).getReg .x1 &&& ~~~1#64)
    have hm : MemEqOutside scratch s z :=
      (frame0.trans (MemEqOutside.grow (hashFrame call ans 0x3200 env.response (by decide)) (by decide))).trans pframe
    refine (Run.done ans retSteps).weaken le_rfl le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by change call.getReg .x1 &&& ~~~1#64 = ret; rw [hra, pack_return ret retAl],
      hsp, h18, idx, n0, n1, rr0, rr1,
      env.keep env.gp.symm rfl rfl rfl hm, div,
      fun a ha => hm a (scratch_below sp (by have := stk.lower; omega) a ha)⟩
  have combined := (Run.pre prep (callHash.bind tail)).weaken (k' := 26) (c' := 160)
    (by decide) (by change 17 + (130 * 1 + 11) ≤ 160; decide) (fun _ _ h => h)
  simpa only [bind_pure] using combined

private def treeSteps : Nat → Nat
  | 0 => 25001
  | h + 1 => 2 * treeSteps h + 40

private def treeCycles : Nat → Nat
  | 0 => 150001
  | h + 1 => 2 * treeCycles h + 175

private def TreeRunner (seed : BitVec 128) (h : Nat) : Prop :=
  ∀ b (s : MachineState) (sp ret : Word), h ≤ 9 → (b + 1) * 2 ^ h ≤ 512 → Stack sp h →
    ret.toNat % 4 = 0 → s.pc = 0x1028 → s.getReg .x2 = sp →
    s.getReg .x18 = BitVec.ofNat 64 h → s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h b) →
    s.getReg .x1 = ret → Env s seed → (0 < b → s.getReg .x31 = 148#64) →
    Run s (treehashM seed h b) (treeSteps h) (treeCycles h)
      (fun z raw => TreePost s z seed h b sp ret raw)

private theorem treeRun_zero (seed : BitVec 128) : TreeRunner seed 0 := by
  unfold TreeRunner
  intro b s sp ret _ bound stk retAl pc spReg height idx ra env div
  let t := treeBranch.res.toState s
  have p : Steps image s 1 1 t :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have ht : t.pc = 0x1090 := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height]; rfl
  have e : Env t seed := env.keep rfl rfl env.response env.requestLen (fun _ _ => rfl)
  have sub := leafRun e ht spReg height (by change s.getReg .x19 = _; simpa [firstLeafIndex] using idx)
    ra retAl stk.lower (nodeIndexBound 0 b bound) div
  exact (Run.pre p sub).weaken (by decide) (by decide) fun z raw hp => { hp with frame := fun a ha => hp.frame a ha }

private theorem enterLeft {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h + 1 ≤ 9) (stk : Stack sp (h + 1)) (pc : s.pc = 0x1028)
    (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 (h + 1))
    (idx : s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex (h + 1) b)) (ra : s.getReg .x1 = ret) (env : Env s seed) :
    ∃ l, Steps image s 5 5 l ∧ l.pc = 0x1028 ∧ l.getReg .x2 = childStack sp ∧
      l.getReg .x18 = BitVec.ofNat 64 h ∧ l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2 * b)) ∧
      l.getReg .x1 = 0x103c ∧ Env l seed ∧ l.getMem (childStack sp) = ret ∧
      (∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) ∧ l.getReg .x31 = s.getReg .x31 := by
  let r := treeBranch.res.toState s
  let l := left.res.toState r
  have branch : Steps image s 1 1 r :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have rpc : r.pc = 0x102c := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height, beq_false_of_ne (ofNat64_ne (by omega) (by decide) (by omega))]; rfl
  have lObl : left.res.obligs r := by
    change accessValid (s.getReg .x2 + (-24 : Word)) 8 = true
    rw [spReg]; simpa only [BitVec.add_zero] using slotAccess stk (offset := 0) (by decide)
  have lPre : Steps image r 4 4 l := path_steps left lObl (entry _ rpc)
  have lWord (a : Word) : l.getMem a = if a = childStack sp then s.getReg .x1 else s.getMem a := by
    change (if a = s.getReg .x2 + (-24 : Word) then s.getReg .x1 else s.getMem a) = _; rw [spReg]
  have lFrame : ∀ a, a ≠ childStack sp → l.getMem a = s.getMem a := fun a ne => by rw [lWord, if_neg ne]
  have lEnv : Env l seed := by
    refine ⟨env.gp, env.service, env.response, env.requestLen, (lFrame _ ?_).trans env.seed0, (lFrame _ ?_).trans env.seed1, ?_⟩
    · intro e; have low := stk.child.lower; rw [← e] at low; change 0x4000 + 24 * h ≤ 16 at low; omega
    · intro e; have low := stk.child.lower; rw [← e] at low; change 0x4000 + 24 * h ≤ 24 at low; omega
    · intro a ha
      refine (lFrame _ ?_).trans (env.clean a ha)
      intro e; have low := stk.child.lower; rw [← e] at low
      have high : a.toNat < 0x4000 := by
        simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
        rcases ha with ha | ⟨i, hi, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [bv_ofNat_toNat_small (by omega)]; omega
      omega
  exact ⟨l, branch.trans lPre, rfl, by change s.getReg .x2 + (-24 : Word) = _; rw [spReg],
    by change s.getReg .x18 + 0xffffffffffffffff#64 = _; rw [height, bv_ofNat_add_neg1 (by omega)],
    by change s.getReg .x19 = _; rw [idx, leftIndex], rfl, lEnv, by rw [lWord, if_pos rfl, ra], lFrame, rfl⟩

private theorem enterRight {u : MachineState} {seed : BitVec 128} {b h : Nat} {sp : Word}
    (stk : Stack sp (h + 1)) (pc : u.pc = 0x103c)
    (spReg : u.getReg .x2 = childStack sp) (height : u.getReg .x18 = BitVec.ofNat 64 h)
    (idx : u.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h (2 * b))) (env : Env u seed) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = 0x1028 ∧ v.getReg .x2 = childStack sp ∧
      v.getReg .x18 = BitVec.ofNat 64 h ∧ v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2 * b + 1)) ∧
      v.getReg .x1 = 0x104c ∧ Env v seed ∧
      (∀ a : Word, v.getMem a =
        if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then u.getReg .x14 else u.getMem a) ∧
      (∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → v.getMem a = u.getMem a) ∧
      (∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a) ∧ v.getReg .x31 = u.getReg .x31 := by
  let v := right.res.toState u
  have rObl : right.res.obligs u := by
    change accessValid (u.getReg .x2 + 16) 8 = true ∧ accessValid (u.getReg .x2 + 8) 8 = true
    rw [spReg]; exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 8) (by decide)⟩
  have prep : Steps image u 4 4 v := path_steps right rObl (entry _ pc)
  have rWord (a : Word) : v.getMem a =
      if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then u.getReg .x14 else u.getMem a := by
    change (if a = u.getReg .x2 + 16 then u.getReg .x15 else if a = u.getReg .x2 + 8 then u.getReg .x14 else u.getMem a) = _
    rw [spReg]
  have rFrame (a : Word) (n1 : a ≠ childStack sp + 8) (n2 : a ≠ childStack sp + 16) : v.getMem a = u.getMem a := by
    rw [rWord, if_neg n1, if_neg n2]
  have rEnv : Env v seed := by
    have early (a : Word) (ha : a.toNat < 0x4000) : v.getMem a = u.getMem a := by
      apply rFrame <;> intro e
      · rw [e, childFrame8 stk] at ha; have := stk.lower; omega
      · rw [e, childFrame16 stk] at ha; have := stk.lower; omega
    refine ⟨env.gp, env.service, env.response, env.requestLen, (early _ (by decide)).trans env.seed0,
      (early _ (by decide)).trans env.seed1, fun a ha => (early _ ?_).trans (env.clean a ha)⟩
    simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ha | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [bv_ofNat_toNat_small (by omega)]; omega
  exact ⟨v, prep, rfl, spReg, height, by change u.getReg .x19 + 1#64 = _; rw [idx, rightIndex], rfl,
    rEnv, rWord, rFrame, frameFromBeforePair stk rFrame, rfl⟩

private theorem treeRun_succ (seed : BitVec 128) (h : Nat) (ih : TreeRunner seed h) :
    TreeRunner seed (h + 1) := by
  unfold TreeRunner at ih ⊢
  intro b s sp ret hh bound stk retAl pc spReg height idx ra env div
  obtain ⟨l, lPre, lPC, lSP, lH, lIndex, lRA, lEnv, lSaved, lFrame, lDiv⟩ :=
    enterLeft hh stk pc spReg height idx ra env
  have cb := boundedChild bound
  have first := ih (2 * b) l (childStack sp) 0x103c (by omega) cb.1 stk.child (by decide)
    lPC lSP lH lIndex lRA lEnv (fun earlier => lDiv.trans (div (by omega)))
  rw [treehashM]
  refine (Run.pre lPre (first.bind (k' := treeSteps h + 30) (c' := treeCycles h + 164) fun u rawL hp => ?_)).weaken
    (by simp [treeSteps]; omega) (by simp [treeCycles]; omega) (fun _ _ hz => hz)
  obtain ⟨v, rPrep, vPC, vSP, vH, rIndex, vRA, rEnv, rWord, rFrame, frameV, rDiv⟩ :=
    enterRight stk hp.pc hp.stack hp.height hp.index hp.env
  have second := ih (2 * b + 1) v (childStack sp) 0x104c (by omega) cb.2 stk.child (by decide)
    vPC vSP vH rIndex vRA rEnv (fun _ => rDiv.trans hp.divisor)
  refine (Run.pre rPrep (second.bind (k' := 26) (c' := 160) fun w rawR hw => ?_)).weaken
    (by omega) (by omega) (fun _ _ hz => hz)
  have hne8 : childStack sp ≠ childStack sp + 8 := by
    intro e; have h0 := congrArg BitVec.toNat e
    rw [childStack_toNat stk, childFrame8 stk] at h0; omega
  have hne16 : childStack sp ≠ childStack sp + 16 := by
    intro e; have h0 := congrArg BitVec.toNat e
    rw [childStack_toNat stk, childFrame16 stk] at h0; omega
  have hne816 : childStack sp + 8 ≠ childStack sp + 16 := by
    intro e; have h0 := congrArg BitVec.toNat e
    rw [childFrame8 stk, childFrame16 stk] at h0; omega
  have wRA : w.getMem (childStack sp) = ret :=
    (hw.frame _ le_rfl).trans ((rFrame _ hne8 hne16).trans ((hp.frame _ le_rfl).trans lSaved))
  have w0 : w.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf rawL) :=
    (hw.frame _ (by rw [childStack_toNat stk, childFrame8 stk]; omega)).trans
      (by rw [rWord, if_neg hne816, if_pos rfl]; exact hp.node0)
  have w1 : w.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf rawL) :=
    (hw.frame _ (by rw [childStack_toNat stk, childFrame16 stk]; omega)).trans
      (by rw [rWord, if_pos rfl]; exact hp.node1)
  have m := treeMerge hh bound stk retAl hw.pc hw.stack hw.height (by have hi := hw.index; rwa [rightLastLeaf] at hi)
    hw.env hw.divisor rawL rawR wRA w0 w1 hw.node0 hw.node1
  exact m.weaken le_rfl le_rfl fun z raw hz =>
    { hz with frame := fun a ha =>
        have hc : (childStack sp).toNat ≤ a.toNat := by rw [childStack_toNat stk]; omega
        (hz.frame a ha).trans ((hw.frame a hc).trans ((frameV a ha).trans ((hp.frame a hc).trans (frameFromBeforePush stk lFrame a ha)))) }

private theorem treeRun_root (seed : BitVec 128) : TreeRunner seed 9 := by
  refine treeRun_succ seed 8 ?_
  refine treeRun_succ seed 7 ?_
  refine treeRun_succ seed 6 ?_
  refine treeRun_succ seed 5 ?_
  refine treeRun_succ seed 4 ?_
  refine treeRun_succ seed 3 ?_
  refine treeRun_succ seed 2 ?_
  refine treeRun_succ seed 1 ?_
  refine treeRun_succ seed 0 ?_
  exact treeRun_zero seed

/-! ### Top-Level `keygen_execSim`, `keygen_output`, `keygen_termination` -/

private theorem loadedZeroReg (sk : SecretKey) (r : Reg) (hr : Reg.x2 ≠ r) :
    (loaded sk).getReg r = 0#64 := by
  unfold loaded initialState inputBuffers
  simp only [List.foldl_cons, List.foldl_nil, MachineState.getReg_setReg_ne _ _ _ _ hr,
    MachineState.getReg_writeBytesAsWords]
  cases r <;> rfl

private theorem loadedZeroMem (sk : SecretKey) (a : Word) (ha : 32 ≤ a.toNat) :
    (loaded sk).getMem a = 0#64 := by
  unfold loaded initialState inputBuffers
  simp only [compactSubmission, compactImages, Machine.Images.submission,
    Machine.Images.m167Layout, List.foldl_cons, List.foldl_nil,
    show compactImage.data = [] from rfl, MachineState.writeBytesAsWords, MachineState.getMem_setReg]
  change (Riscv.initialMachine.writeBytesAsWords 0 (bytes sk)).getMem a = 0#64
  have frame (j : Nat) (hj : 8 * j < (bytes sk).length) : a ≠ (0 : Word) + BitVec.ofNat 64 (8 * j) := by
    intro ne
    have size : (bytes sk).length = 32 := by simp [bytes]
    rw [size] at hj
    rw [ne] at ha
    change 32 ≤ (0#64 + BitVec.ofNat 64 (8 * j)).toNat at ha
    rw [BitVec.zero_add, bv_ofNat_toNat_small (by omega)] at ha
    omega
  exact getMem_writeBytesAsWords_ne Riscv.initialMachine 0 (bytes sk) a frame

private theorem zeroAddrRange (a : Word) (ha : a ∈ zeros) : 32 ≤ a.toNat ∨ a = 8 := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ha | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · left; rw [bv_ofNat_toNat_small (by omega)]; omega

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun exec out blks _ =>
        exec.exit = .success ∧
        exec.cycles < CYCLE_LIMIT ∧
        exec.compressions = blks ∧
        out = some (readOutput m167Sizes Machine.Images.m167Layout .keygen exec.state))
      (Riscv.execute compactImage CYCLE_LIMIT (initialState compactSubmission .keygen sk))
      (keygenIdeal sk) := by
  let s := loaded sk
  let t := setup.res.toState s
  obtain ⟨pc, sp, sk0, sk1⟩ := compactInitial sk
  change s.pc = 0x1000 at pc
  change s.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES at sp
  have pre : Steps image s 6 6 t := path_steps setup trivial (entry s pc)
  have env : Env t (skSeedOf sk) := by
    refine ⟨rfl, loadedZeroReg sk .x5 (by decide), rfl, rfl, sk0, sk1, ?_⟩
    intro a ha
    rcases zeroAddrRange a ha with h | rfl
    · have ne : a ≠ 8 := by intro eq; rw [eq] at h; exact (by decide : ¬32 ≤ (8 : Word).toNat) h
      change (if a = 8 then 0 else s.getMem a) = _
      rw [if_neg ne]; exact loadedZeroMem sk a h
    · rfl
  have stack : Stack (BitVec.ofNat 64 MEMORY_BYTES) 9 := ⟨by decide, by decide, by decide⟩
  have run := treeRun_root (skSeedOf sk) 0 t (BitVec.ofNat 64 MEMORY_BYTES) 0x1018
    (by decide) (by decide) stack (by decide) rfl sp rfl
    (by change (loaded sk).getReg .x19 = 0#64; exact loadedZeroReg sk .x19 (by decide))
    rfl env (by intro h; omega)
  have hs := Run.pre pre run
  have withFinish := SimRun.then_steps hs.sim (f := fun z => finish.res.toState z) (k := 5) (cyc := 5)
    (fun z _ _ hz _ => path_steps finish trivial (entry z hz.1.pc))
  have assembled := withFinish.map (fun raw => some (pkRootOf raw))
  have ideal : (fun raw => some (pkRootOf raw)) <$> treehashM (skSeedOf sk) 9 0 = keygenIdeal sk := by
    unfold keygenIdeal; rw [map_eq_bind_pure_comp]; rfl
  rw [ideal] at assembled
  refine assembled.halt (fuel := CYCLE_LIMIT) (by decide) ?_
  rintro z out cost ⟨raw, ⟨u, base, ⟨post, bound⟩, _, rfl, rfl⟩, rfl⟩ _
  refine ⟨path_ecall finish trivial rfl, rfl, ?_, ?_, rfl, ?_⟩
  · rfl
  · have fit : 6 + treeCycles 9 + 5 + 1 < CYCLE_LIMIT := by decide
    simp only [ExecCost.add]; omega
  · have lo : (finish.res.toState u).getMem 32#64 = raw.extractLsb' 0 64 := post.raw0
    have hi : (finish.res.toState u).getMem 40#64 = raw.extractLsb' 64 64 := post.raw1
    simp only [readOutput, Machine.Images.m167Layout, readBuffer_pk_eq_pkRoot _ raw lo hi]
    rfl

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := by
  have hev := (keygen_execSim sk).eval h
  obtain ⟨hexit, _, _, hout⟩ := hev
  unfold Submission.run
  rw [show compactSubmission.image .keygen = compactImage from rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  rw [if_pos hexit, show compactSubmission.sizes = m167Sizes from rfl,
    show compactSubmission.layout = Machine.Images.m167Layout from rfl, ← hout]
  rfl

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, hcyc, _, _⟩ := (keygen_execSim sk).eval h
  have himg : compactSubmission.image .keygen = compactImage := rfl
  rw [evalWithAnswerFn_run_keygen_cycles h compactSubmission sk, himg]
  exact hcyc

end ShrincsGolfCandidate.M167_2832.SmallKeygen
