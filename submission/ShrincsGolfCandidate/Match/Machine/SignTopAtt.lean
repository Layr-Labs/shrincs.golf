-- Modified 2026-12-15 (second and third follow-up entries): salt-retry limit set to 50,331,648, then to 37,748,736.
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.Machine.Dig

section E1SignTopEnv

/-! # Lane S0: what the attempt loop keeps, and the search for a digest -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Runs -/

/-- Straight-line steps, then a run. -/
theorem srun {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-- Straight-line steps that end the computation. -/
theorem sdone {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t) (hq : Q t v ⟨k, cyc, 0, 0⟩) (hm : k ≤ m) : SimRun image s (pure v) m Q :=
  (SimRun.of_steps_val v hs).conseq hm (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact hq)

/-- A run, then the rest of the ideal computation. -/
theorem sbind {image : Image} {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : SimRun image s p m₁ P)
    (hf : ∀ t a c, P t a c → SimRun image t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : SimRun image s (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-! ### Blocks of the main program -/

/-- Address of instruction `i`. -/
abbrev mP (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)
abbrev mC (i n : Nat) : List (BitVec 32) := (CODE_sg_start.drop i).take n

theorem m_steps (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_sg_start i n hin) s hpc ho

theorem m_steps_cold (i n : Nat) {r : Result} (h : symRun {} (mC i n) (mP i) 60 = some r) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (ho : r.obligsSafe s)
    (hcs : VmSafe.symRunConstSafe {} (mC i n) (mP i) 60 SymState.init = true := by decide)
    (hcold : HybridSafe.coldRangeBool (mP i) (mC i n).length = true := by decide) :
    HybridSafe.ColdSteps s r.steps r.cycles (r.toState s) :=
  HybridSafe.symRun_cold_sound h (CodeAt.sub codeAt_SG_sg_start i n hin) s hpc ho hcs hcold

/-! ### Memory that the loop keeps -/

/-- Top node `i` without its 19 matched bits. -/
def TA (t3 : Scheme.Top) (i : Nat) : Nat := (if i = 0 then t3.pair.1 else t3.pair.2).val.toNat / 2 ^ mBit 3 1 / PK_R

/-- Residues and quotients of the two top nodes. -/
def TopAt (s : MachineState) (t3 : Scheme.Top) : Prop :=
  s.getMem 0x1380#64 = BitVec.ofNat 64 (TA t3 0 % HMSG_T) ∧ s.getMem 0x1388#64 = BitVec.ofNat 64 (TA t3 1 % HMSG_T) ∧
  W2At s 0x1390#64 (TA t3 0 / HMSG_T) ∧ W2At s 0x13a0#64 (TA t3 1 / HMSG_T)

structure Fixed (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) : Prop where
  sd : SkSeedInMem s seed
  ms : MsgInMem s msg
  ro : RodataAt s
  tb : MsTabs s
  lv : TopTreeAt s t3
  cache : SparseCacheAt s t3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)
  top : TopAt s t3
  /-- The table of the digest decoder (2,760), between the counting tables and the data section. -/
  mt : CodeW.Dig.M.MidTabAt s

/-- Addresses behind `Fixed`. -/
def Prot (n : Nat) : Prop := n < 80 ∨ 0x1380 ≤ n ∧ n < 0x13b0 ∨ 0x10000 ≤ n ∧ n < 0x40000 ∨ 0x50000 ≤ n ∧ n < 0x58000 ∨ 0xde0000 ≤ n ∧ n < 0xfcfb00 ∨ RO_R0 ≤ n
instance (n : Nat) : Decidable (Prot n) := by unfold Prot; infer_instance

/-! ### Frames of trees -/

theorem node_keep {s t : MachineState} {nd : Node} {n : Nat} (hn : n < 2 ^ 32) (h : NodeAt s (BitVec.ofNat 64 n) nd)
    (hm : ∀ a : Word, n ≤ a.toNat ∧ a.toNat ≤ n + 16 → t.getMem a = s.getMem a) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun k hk => by
    rw [bv_ofNat_add]; exact hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  exact ⟨(hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans h.1, (e 8 (by omega)).trans h.2.1, (e 16 (by omega)).trans h.2.2⟩

/-- Levels below a node. -/
def dep : Tr → Nat
  | .tip _ => 0
  | .join _ _ a b => max (dep a) (dep b) + 1

theorem VTAt.frame {s t : MachineState} {H N : Nat} (hH : H + 32 * N < 2 ^ 32) (hm : ∀ a : Word, H ≤ a.toNat → a.toNat < H + 32 * N → t.getMem a = s.getMem a) :
    ∀ (tr : Tr) (x : VT) (i n : Nat), Fit tr x → dep tr ≤ n → (i + 1) * 2 ^ n ≤ N → VTAt s (BitVec.ofNat 64 H) x i → VTAt t (BitVec.ofNat 64 H) x i
  | .tip _, .low v m _, i, n, _, _, hN, h => by
    have : (i + 1) * 1 ≤ (i + 1) * 2 ^ n := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    obtain ⟨h1, h2⟩ := h
    rw [bv_ofNat_add] at h1 h2
    refine ⟨?_, ?_⟩ <;> rw [bv_ofNat_add]
    · exact node_keep (by omega) h1 fun a ha => hm a (by omega) (by omega)
    · exact (hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans h2
  | .join _ _ a b, .up v x y _, i, 0, _, hd, _, _ => by simp [dep] at hd
  | .join _ _ a b, .up v x y _, i, n + 1, hf, hd, hN, h => by
    have h1 : (i + 1) * 1 ≤ (i + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    have e : (i + 1) * 2 ^ (n + 1) = (2 * i + 1 + 1) * 2 ^ n := by rw [pow_succ]; ring
    have h2 : (2 * i + 1) * 2 ^ n ≤ (2 * i + 1 + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    simp only [dep] at hd
    obtain ⟨g1, g2, g3⟩ := h
    rw [bv_ofNat_add] at g1
    refine ⟨?_, VTAt.frame hH hm a x (2 * i) n hf.2.1 (by omega) (by omega) g2, VTAt.frame hH hm b y (2 * i + 1) n hf.2.2 (by omega) (by omega) g3⟩
    rw [bv_ofNat_add]; exact node_keep (by omega) g1 fun a ha => hm a (by omega) (by omega)
  | .tip _, .up _ _ _ _, _, _, hf, _, _, _ => hf.elim
  | .join _ _ _ _, .low _ _ _, _, _, hf, _, _, _ => hf.elim

/-- The two children of the root of the top tree. -/
theorem shape3 : ∃ b n x y, htShape 3 = .join b n x y ∧ dep x ≤ 8 ∧ dep y ≤ 8 := by
  have hd : ∀ t : Tr, dep t ≤ 9 → (match t with | .join _ _ _ _ => true | _ => false) = true → ∃ b n x y, t = .join b n x y ∧ dep x ≤ 8 ∧ dep y ≤ 8 := by
    intro t h1 h2
    cases t with
    | tip r => cases h2
    | join b n x y => simp only [dep] at h1; exact ⟨b, n, x, y, rfl, by omega, by omega⟩
  exact hd _ (by decide +kernel) (by decide +kernel)

theorem _root_.ShrincsGolfCandidate.S2769.Machine.TopTreeAt.frame {s t : MachineState} {t3 : Scheme.Top} (h : TopTreeAt s t3)
    (hm : ∀ a : Word, 0x50000 ≤ a.toNat ∧ a.toNat < 0x58000 → t.getMem a = s.getMem a) : TopTreeAt t t3 := by
  refine ⟨?_⟩
  obtain ⟨b, n, x, y, e, hx, hy⟩ := shape3
  have hf := h.pair.fit
  refine ⟨hf, ?_, ?_⟩ <;> rw [e] at hf
  · exact VTAt.frame (H := 0x50000) (N := 1024) (by decide) (fun a h1 h2 => hm a ⟨h1, by omega⟩) x _ 2 8 hf.1 hx (by decide) h.pair.left
  · exact VTAt.frame (H := 0x50000) (N := 1024) (by decide) (fun a h1 h2 => hm a ⟨h1, by omega⟩) y _ 3 8 hf.2 hy (by decide) h.pair.right

/-! ### What the loop keeps -/

theorem Fixed.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} (h : Fixed s seed msg t3)
    (hm : ∀ a : Word, Prot a.toNat → t.getMem a = s.getMem a) : Fixed t seed msg t3 := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have e : ∀ n, n < 2 ^ 64 → Prot n → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by rwa [bv_ofNat_toNat_of_lt h1])
  refine ⟨⟨(hm _ (by decide)).trans h.sd.1, (hm _ (by decide)).trans h.sd.2⟩, fun i hi => (e _ (by omega) (Or.inl (by omega))).trans (h.ms i hi),
    fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.ro i hi), fun k hk i hi => ?_, h.lv.frame fun a ha => hm a (Or.inr (Or.inr (Or.inr (Or.inl ha)))), h.cache.frame fun a ha => hm a (by unfold Prot; omega), fun l hl k hk x hx => ?_, ?_,
    ⟨fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r0 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r1 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.r14 i hi),
     fun i hi => (e _ (by omega) (by unfold Prot; omega)).trans (h.mt.mid i hi)⟩⟩
  · have upper := (ms_room.1 k hk).1
    have := h.tb k hk i hi
    rw [bv_ofNat_add] at this ⊢
    exact (e _ (by omega) (by unfold Prot; omega)).trans this
  · have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
    have h2 : htV l ≤ 445 := by interval_cases l <;> decide
    exact (e _ (by omega) (by unfold Prot; omega)).trans (h.dp l hl k hk x hx)
  · obtain ⟨a, b, c, d⟩ := h.top
    exact ⟨(hm _ (by decide)).trans a, (hm _ (by decide)).trans b, ⟨(hm _ (by decide)).trans c.1, (hm _ (by decide)).trans c.2⟩,
      ⟨(hm _ (by decide)).trans d.1, (hm _ (by decide)).trans d.2⟩⟩


/-- The two bitmaps, the counts, the lower failures and the selected heaps. -/
def Preserves (s t : MachineState) := ∀ a : Word,
    (0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ 0x740000 ≤ a.toNat ∧ a.toNat < 0xde0000) →
      t.getMem a = s.getMem a

open Retry

theorem Preserves.eq {s t : MachineState} (h : Preserves s t) (n : Nat)
    (hn : 0x60000 ≤ n ∧ n < 0x70000 ∨ 0x740000 ≤ n ∧ n < 0xde0000) :
    cell t n = cell s n := h _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hn)

theorem ht_dep : ∀ l < 3, dep (htShape l) ≤ 10 := by decide +kernel

theorem winFrame {s t : MachineState} {l i tree : Nat} {w : Selected}
    (h : Preserves s t) (hl : l < 3) (hi : i ≤ 25) (a : WinAt s l i tree w) :
    WinAt t l i tree w := by
  have room : 0x740000 ≤ heap l i ∧ heap l i + 32*2048 ≤ 0xde0000 := by
    unfold heap base; split_ifs <;> omega
  have recEq : ∀ b ≤ 256, cell t (recordAt l i + b) = cell s (recordAt l i + b) :=
    fun b hb => h.eq _ (by unfold recordAt base; omega)
  refine ⟨a.bound,(recEq 0 (by decide)).trans a.key,?_,a.size,fun c hc => ?_⟩
  · have f := a.pair.fit
    have d := ht_dep l hl
    have keep : ∀ b : Word, heap l i ≤ b.toNat → b.toNat < heap l i + 32*2048 →
        t.getMem b = s.getMem b := fun b bl bh => h b (by omega)
    refine ⟨f,?_,?_⟩ <;> cases e : htShape l with
    | tip => rw [e] at f; exact f.elim
    | join β n left right =>
      rw [e] at f d
      simp only [dep] at d
      first
      | exact VTAt.frame (N:=2048) (by omega) keep left _ 2 9 f.1 (by omega) (by decide) a.pair.left
      | exact VTAt.frame (N:=2048) (by omega) keep right _ 3 9 f.2 (by omega) (by decide) a.pair.right
  · have : htL (l+1) ≤ 22 := by interval_cases l <;> decide
    exact ⟨(a.digit c hc).1,(recEq _ (by omega)).trans (a.digit c hc).2⟩

theorem cacheFrame {s t : MachineState} {n : Nat} {c : PrefixCache}
    (p : PrefixAt s n c) (h : Preserves s t) : PrefixAt t n c := by
  have hn := p.count
  unfold REJ_CAP at hn
  have bad : ∀ (a : Nat), 0x740100 ≤ a → a ≤ 0x740200 →
      ∀ xs : List Nat, xs.length ≤ n → BadList s a xs → BadList t a xs := by
    intro a lo up xs
    induction xs with
    | nil => exact fun _ _ => trivial
    | cons x xs ih =>
      intro len g
      rw [List.length_cons] at len
      exact ⟨g.1,(h.eq _ (by omega)).trans g.2.1,ih (by omega) g.2.2⟩
  refine ⟨p.count,fun i hi => ?_,fun i hi => ?_,
    ⟨p.b1.1,(h.eq _ (by decide)).trans p.b1.2.1,bad _ (by decide) (by decide) _ p.b1.1 p.b1.2.2⟩,
    ⟨p.b0.1,(h.eq _ (by decide)).trans p.b0.2.1,bad _ (by decide) (by decide) _ p.b0.1 p.b0.2.2⟩,?_⟩
  · rw [← p.b3 i hi,bit,bit,h.eq _ (by omega)]
  · rw [← p.b2 i hi,bit,bit,h.eq _ (by omega)]
  intro l hl
  obtain ⟨sz,cnt,w⟩ := p.win l hl
  refine ⟨sz,(h.eq _ (by omega)).trans cnt,?_⟩
  generalize wins l c.wins = xs at sz w ⊢
  clear cnt
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨key,y⟩ := a
    rw [List.length_cons] at sz
    exact ⟨winFrame h hl (by omega) w.1,ih (by omega) w.2⟩
/-- A bitmap. -/
def Bits (s : MachineState) (base n : Nat) (f : Nat → Bool) : Prop := ∀ i < n, (s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64)))).getLsbD (i % 64) = f i

def f3 (b3 : List Nat) (i : Nat) : Bool := b3.contains i
def f2 (b2 : List (Nat × Nat)) (i : Nat) : Bool := b2.contains (i / 512, i % 512)

structure Regs (s : MachineState) (t3 : Scheme.Top) (r0 : MRVal) (trial rej : Nat) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0
  x8 : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (M_FTS)
  x20 : s.getReg .x20 = BitVec.ofNat 64 rej
  x21 : s.getReg .x21 = 0x1380#64
  x22 : s.getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

/-- Everything that holds at the head of the loop, apart from the hash input. -/
structure Env (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Prop where
  fx : Fixed s seed msg t3
  m3 : Bits s 0x60000 512 (f3 b3)
  m2 : Bits s 0x61000 (2 ^ 18) (f2 b2)
  rg : Regs s t3 r0 trial rej

theorem Bits.frame {s t : MachineState} {base n : Nat} {f : Nat → Bool} (h : Bits s base n f) (hb : base + n < 2 ^ 40)
    (hm : ∀ a : Word, base ≤ a.toNat → a.toNat < base + n / 8 + 8 → t.getMem a = s.getMem a) : Bits t base n f := fun i hi => by
  have e : (BitVec.ofNat 64 (base + 8 * (i / 64))).toNat = base + 8 * (i / 64) := bv_ofNat_toNat_of_lt (by omega)
  rw [hm _ (by rw [e]; omega) (by rw [e]; omega)]; exact h i hi

/-- Registers that the loop body may change. -/
def bClob : List Reg := callerClob ++ [.x24, .x25]

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (hr : RegsPreserved bClob s t)
    (hm : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → t.getMem a = s.getMem a) : Env t seed msg t3 r0 trial rej b3 b2 where
  fx := h.fx.frame fun a ha => hm a (Or.inl ha)
  m3 := h.m3.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  m2 := h.m2.frame (by decide) fun a h1 h2 => hm a (Or.inr (by omega))
  rg := ⟨(hr _ (by decide)).trans h.rg.x2, (hr _ (by decide)).trans h.rg.x8, (hr _ (by decide)).trans h.rg.x9, (hr _ (by decide)).trans h.rg.x18,
    (hr _ (by decide)).trans h.rg.x19, (hr _ (by decide)).trans h.rg.x20, (hr _ (by decide)).trans h.rg.x21, (hr _ (by decide)).trans h.rg.x22, (hr _ (by decide)).trans h.rg.x23⟩

/-- The fixed words of the hash input. -/
def BufAt (s : MachineState) (msg : Message) : Prop := s.getMem 0x1000#64 = 3#64 ∧ (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1018 + 8 * i)) = msg.extractLsb' (64 * i) 64) ∧
  s.getMem 0x1038#64 = 0#64

theorem BufAt.frame {s t : MachineState} {msg : Message} (h : BufAt s msg) (hm : ∀ a : Word, 0x1000 ≤ a.toNat ∧ a.toNat < 0x1008 ∨ 0x1018 ≤ a.toNat ∧ a.toNat < 0x1040 → t.getMem a = s.getMem a) :
    BufAt t msg := ⟨(hm _ (by decide)).trans h.1, fun i hi => (hm _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h.2.1 i hi), (hm _ (by decide)).trans h.2.2⟩

/-! ### Numbers -/

/-- Salt number `i`. -/
theorem rAt_words (r0 : MRVal) (i : Nat) (hi : i < 2 ^ 64) :
    let lo : Word := BitVec.ofNat 64 (r0.toNat % 2 ^ 64) + BitVec.ofNat 64 i
    lo = (rAtM r0 i).extractLsb' 0 64 ∧ ((BitVec.ofNat 64 (r0.toNat / 2 ^ 64) + (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64)) <<< SALT_SH) >>> SALT_SH =
      ((rAtM r0 i).extractLsb' 64 SALT_HI).setWidth 64 := by
  intro lo
  have h0 : r0.toNat < 2 ^ SALT_BITS := r0.isLt
  have hr : (rAtM r0 i).toNat = (r0.toNat + i) % 2 ^ SALT_BITS := by
    unfold rAtM; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ SALT_BITS by unfold SALT_BITS; omega)]
  have hl : lo.toNat = (r0.toNat + i) % 2 ^ 64 := by
    simp only [lo, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hc : (if lo.ult (BitVec.ofNat 64 (r0.toNat % 2 ^ 64)) then 1#64 else 0#64) = BitVec.ofNat 64 ((r0.toNat % 2 ^ 64 + i) / 2 ^ 64) := by
    rw [bv_ult_eq, hl, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))]
    by_cases h : r0.toNat % 2 ^ 64 + i < 2 ^ 64
    · rw [if_neg (by rw [decide_eq_true_eq]; omega), Nat.div_eq_of_lt h]
    · rw [if_pos (by rw [decide_eq_true_eq]; omega), show (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = 1 by omega]
  refine ⟨BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [hl, BitVec.extractLsb'_toNat, hr, Nat.shiftRight_zero]; simp only [SALT_BITS, SALT_HI, SALT_SH] at *; omega
  · rw [hc, bv_ofNat_add, show r0.toNat / 2 ^ 64 + (r0.toNat % 2 ^ 64 + i) / 2 ^ 64 = (r0.toNat + i) / 2 ^ 64 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, hr, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    simp only [SALT_BITS, SALT_HI, SALT_SH] at *; omega

/-- Testing a bit. -/
theorem bit_test (w : Word) (i : Nat) : ((w >>> ((BitVec.ofNat 64 i).toNat % 64)) &&& 1#64 != 0#64) = w.getLsbD (i % 64) := by
  rw [show (BitVec.ofNat 64 i).toNat % 64 = i % 64 by rw [BitVec.toNat_ofNat]; omega, BitVec.getLsbD, Nat.testBit]
  generalize i % 64 = k
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, Ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_comm]; rfl

/-- The top sibling of a leaf. -/
theorem topSib_val (t3 : Scheme.Top) {lf : Nat} (h : lf < 412) : topSib t3 lf = if lf / 256 = 0 then t3.pair.2.val else t3.pair.1.val := by
  have hd : htDeep 3 = 312 := rfl
  have h9 : htHeight 3 = 9 := rfl
  have key : ∀ n i, route (n + 1) i = i.testBit n :: route n i := fun n i => by
    unfold route; rw [List.range_succ, List.reverse_append]; rfl
  have lst : ∀ (b : Bool) (bs : List Bool), (openPair t3.pair (b :: bs)).1.getLastD 0 = (if b then t3.pair.1 else t3.pair.2).val := fun b bs => by
    simp only [openPair]; rw [List.getLastD_concat]
  unfold topSib authPath leafRoute pathLen shallow leafIdx
  rw [hd, h9]
  by_cases h1 : 312 ≤ lf
  · have tb : (312 / 2 + (lf - 312)).testBit 7 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    rw [if_pos h1, if_pos h1, show 9 - 1 = 7 + 1 from rfl, key, lst, tb, if_neg (show ¬ lf / 256 = 0 by omega)]; rfl
  · rw [if_neg h1, if_neg h1, show 9 - 0 = 8 + 1 from rfl, key, lst]
    by_cases h2 : lf / 256 = 0
    · rw [if_pos h2, show lf.testBit 8 = false by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega]; rfl
    · rw [if_neg h2, show lf.testBit 8 = true by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega]; rfl
/-- What is split into remainder and carry. -/
theorem topStrip (t3 : Scheme.Top) {lf : Nat} (h : lf < 412) : authTopStrip (topSib t3 lf) =
    if lf / 256 = 0 then (TA t3 1 / HMSG_T, TA t3 1 % HMSG_T) else (TA t3 0 / HMSG_T, TA t3 0 % HMSG_T) := by
  rw [topSib_val t3 h]; split <;> rfl

end ShrincsGolfCandidate.S2769.Machine.SgTop

end E1SignTopEnv

section E1SignTopTry

/-! # Lane S0: one digest of the search -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t81 := symRun {} (mC 81 12) (mP 81) 60
shrincs_block t93 := symRun {} (mC 93 12) (mP 93) 60
shrincs_block t106 := symRun {} (mC 106 1) (mP 106) 60
shrincs_block t107 := symRun {} (mC 107 1) (mP 107) 60
shrincs_block t108 := symRun {} (mC 108 2) (mP 108) 60
shrincs_block t110 := symRun {} (mC 110 1) (mP 110) 60
shrincs_block t111 := symRun {} (mC 111 1) (mP 111) 60
shrincs_block t112 := symRun {} (mC 112 1) (mP 112) 60
shrincs_block t113 := symRun {} (mC 113 8) (mP 113) 60
shrincs_block t121 := symRun {} (mC 121 10) (mP 121) 60
shrincs_block t193 := symRun {} (mC 193 2) (mP 193) 60

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-- The salt in two registers. -/
def saltLo (r0 : MRVal) (i : Nat) : Word := (rAtM r0 i).extractLsb' 0 64
def saltHi (r0 : MRVal) (i : Nat) : Word := ((rAtM r0 i).extractLsb' 64 SALT_HI).setWidth 64

/-- `sg_prep_hbuf`. -/
theorem prep_run (s : MachineState) (hpc : s.pc = mP 81) (msg : Message) (h : MsgInMem s msg) : ∃ t, Steps signImage s 12 12 t ∧ t.pc = mP 93 ∧ BufAt t msg ∧
    RegsPreserved [.x5, .x6, .x10] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, m_steps 81 12 t81 (by decide) s hpc (by simp [Result.obligs, t81.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES]), rfl,
    ⟨rfl, fun i hi => ?_, rfl⟩, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [t81.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0

theorem prep_run_cold (s : MachineState) (hpc : s.pc = mP 81) (msg : Message) (h : MsgInMem s msg) : ∃ t, HybridSafe.ColdSteps s 12 12 t ∧ t.pc = mP 93 ∧ BufAt t msg ∧
    RegsPreserved [.x5, .x6, .x10] s t ∧ MemEqOutside [(0x1000, 0x1040)] s t := by
  refine ⟨_, m_steps_cold 81 12 t81 (by decide) s hpc (by simp [Result.obligsSafe, t81.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]), rfl,
    ⟨rfl, fun i hi => ?_, rfl⟩, SymState.regsPreserved rfl s _, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · rw [← h i hi]; interval_cases i <;> rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [t81.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0

/-- Up to the hash call. -/
theorem salt_run (s : MachineState) (hpc : s.pc = mP 93) {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = mP 105 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧ t.getMem 0x1008#64 = saltLo r0 trial ∧ t.getMem 0x1010#64 = saltHi r0 trial ∧ MemEqOutside [(0x1008, 0x1018)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  refine ⟨_, m_steps 93 12 t93 (by decide) s hpc (by simp [Result.obligs, t93.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES]), rfl, rfl, rfl,
    rfl, rfl, SymState.regsPreserved rfl s _, ?_, ?_, SymState.memEqOutside s _ fun kv hkv a ha => ?_⟩
  · change s.getReg .x8 + s.getReg .x18 = _
    rw [h.x8, h.x18]; exact e1
  · rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  · have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [t93.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0

/-- `sg_trial_next`. -/
theorem next_run (s : MachineState) (hpc : s.pc = mP 193) {trial : Nat} (ht : trial < M_FTS) (h18 : s.getReg .x18 = BitVec.ofNat 64 trial)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (M_FTS)) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if trial + 1 < M_FTS then mP 93 else mP 195) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trial + 1) ∧ RegsPreserved [.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have limit : M_FTS = 37748736 := rfl
  have e : s.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [h18]; exact bv_ofNat_add ..
  refine ⟨_, m_steps 193 2 t193 (by decide) s hpc trivial, ?_, e, SymState.regsPreserved rfl s _, fun a => rfl⟩
  change (if (s.getReg .x18 + 1#64).ult (s.getReg .x19) then _ else _) = _
  rw [e, h19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
  by_cases h : trial + 1 < M_FTS
  · rw [if_pos h, if_pos (decide_eq_true h)]; rfl
  · rw [if_neg h, if_neg (by rw [decide_eq_true_eq]; exact h)]; rfl

/-- Word of bit `i` of a bitmap. -/
theorem bitA (i base : Nat) (hi : i < 2 ^ 30) : (BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
  rw [bv_shr_ofNat_eq i 6 (by omega), bv_shl_ofNat_eq _ 3 (by decide) (by omega), bv_ofNat_add]; congr 1; omega
theorem bitOK (i base : Nat) (hi : i < 2 ^ 18) (hb : base ≤ 0x100000) (h8 : base % 8 = 0) : accessValid ((BitVec.ofNat 64 i >>> 6) <<< 3 + BitVec.ofNat 64 base) 8 = true := by
  rw [bitA i base (by omega)]; exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)

/-- Leaves of layers 3 and 2 as one number. -/
theorem idx2 {a b : Nat} (ha : a < 512) (hb : b < 512) : BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 512 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

/-- Tests of the two bitmaps. -/
theorem memo3_run (s : MachineState) (hpc : s.pc = mP 113) {i : Nat} (hi : i < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = (if f i then mP 193 else mP 121) ∧ RegsPreserved [.x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, m_steps 113 8 t113 (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · change accessValid ((s.getReg .x12 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) 8 = true
    rw [h12]; exact bitOK i _ (by omega) (by decide) (by decide)
  · change (if (s.getMem ((s.getReg .x12 >>> 6) <<< 3 + BitVec.ofNat 64 0x60000) >>> ((s.getReg .x12).toNat % 64)) &&& 1#64 != 0#64 then mP 193 else mP 121) = _
    rw [h12, bitA i _ (by omega), bit_test, hb i hi]

theorem memo2_run (s : MachineState) (hpc : s.pc = mP 121) {i j : Nat} (hi : i < 512) (hj : j < 512) (h12 : s.getReg .x12 = BitVec.ofNat 64 i)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 j) {f : Nat → Bool} (hb : Bits s 0x61000 (2 ^ 18) f) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = (if f (i * 512 + j) then mP 193 else mP 131) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, m_steps 121 10 t121 (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩
  · change accessValid (((s.getReg .x12 <<< 9 ||| s.getReg .x13) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) 8 = true
    rw [h12, h13, idx2 hi hj]; exact bitOK _ _ (by omega) (by decide) (by decide)
  · change (if (s.getMem (((s.getReg .x12 <<< 9 ||| s.getReg .x13) >>> 6) <<< 3 + BitVec.ofNat 64 0x61000) >>> ((s.getReg .x12 <<< 9 ||| s.getReg .x13).toNat % 64)) &&& 1#64 != 0#64
      then mP 193 else mP 131) = _
    rw [h12, h13, idx2 hi hj, bitA _ _ (by omega), bit_test, hb _ (by omega)]

/-- The carry test. -/
theorem gate_run (s : MachineState) (hpc : s.pc = mP 108) {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then mP 113 else mP 193) ∧ RegsPreserved [.x5] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true → RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := m_steps 108 2 t108 (by decide) s hpc trivial
  have p1 : (t108.res.toState s).pc = if lf / 256 = 0 then mP 110 else mP 112 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 112 else mP 110) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (t108.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t108.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t108.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := m_steps 110 1 t110 (by decide) u p1 trivial
    have p2 : (t110.res.toState u).pc = if c = TA t3 1 % HMSG_T then mP 111 else mP 193 := by
      change (if u.getReg .x11 != u.getReg .x23 then mP 193 else mP 111) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (m_steps 111 1 t111 (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (m_steps 112 1 t112 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then mP 193 else mP 113) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

/-- The carry target of the search. -/
abbrev tgt (t3 : Scheme.Top) : Nat → Nat := fun lf3 => (authTopStrip (topSib t3 lf3)).2

/-- After a digest: the loop goes on, or an attempt starts. -/
def Verdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = mP 193
  | some gd => if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = mP 193 else
      t.pc = mP 131 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

/-- From the answer of `check_hmsg` to the verdict. -/
theorem verdict_run (s : MachineState) (hpc : s.pc = mP 107) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ans : BitVec 256) (ho : HoutAt s ans)
    (hd : match decodeHMsg ans with
      | none => s.getReg .x10 = 0#64
      | some (gd, carry) => s.getReg .x10 = 1#64 ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k, k ≤ 23 ∧ Steps signImage s k k t ∧ Verdict t t3 b3 b2 ans ∧ RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps signImage s 1 1 (t107.res.toState s) := m_steps 107 1 t107 (by decide) s hpc trivial
  have p1 : (t107.res.toState s).pc = if s.getReg .x10 == 0#64 then mP 193 else mP 108 := rfl
  have r1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s (t107.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t107.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t107.res.toState s = t1 at *
  unfold Verdict decodeHMsgTarget
  rcases hD : decodeHMsg ans with _ | ⟨gd, carry⟩ <;> rw [hD] at hd
  · rw [hd] at p1
    exact ⟨t1, 1, by decide, s1, p1, r1, m1⟩
  obtain ⟨a10, a11, a12, a13⟩ := hd
  rw [a10] at p1
  have hl : gd.pos.lf0.val < 512 ∧ gd.pos.lf1.val < 992 ∧ gd.pos.lf2.val < 512 ∧ gd.pos.lf3.val < 412 := ⟨gd.pos.lf0.isLt, gd.pos.lf1.isLt, gd.pos.lf2.isLt, gd.pos.lf3.isLt⟩
  have hc : carry < 2 ^ 64 := by
    unfold decodeHMsg at hD; split at hD
    · cases hD; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · cases hD
  have rg1 : Regs t1 t3 r0 trial rej := (h.frame (r1.mono (by decide)) fun a _ => m1 a).rg
  obtain ⟨t2, k, hk, s2, p2, r2, m2⟩ := gate_run t1 p1 rg1 hl.2.2.2 hc ((r1 _ (by decide)).trans a11) ((r1 _ (by decide)).trans a12)
  have r12 := r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x29]) (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  dsimp only
  by_cases h1 : carry = tgt t3 gd.pos.lf3.val
  swap
  · rw [if_neg h1] at p2
    simp only [if_neg h1]
    exact ⟨t2, _, by omega, s1.trans s2, p2, r12, m12⟩
  rw [if_pos h1] at p2
  simp only [if_pos h1]
  have e2 := h.frame (r12.mono (by decide)) fun a _ => m12 a
  obtain ⟨t3, s3, p3, r3, m3⟩ := memo3_run t2 p2 (i := gd.pos.lf3.val) (by omega) ((r12 _ (by decide)).trans a12) e2.m3
  have r13 := r12.trans r3 (c := [.x5, .x6, .x7, .x28, .x29]) (by decide) (by decide)
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans (m12 a)
  by_cases h3 : b3.contains gd.pos.lf3.val = true
  · rw [show f3 b3 gd.pos.lf3.val = true from h3, if_pos rfl] at p3
    simp only [h3, Bool.true_or, ↓reduceIte]
    exact ⟨t3, _, by omega, (s1.trans s2).trans s3, p3, r13, m13⟩
  rw [if_neg (show ¬ f3 b3 gd.pos.lf3.val = true from h3)] at p3
  rw [Bool.eq_false_iff.2 h3, Bool.false_or]
  have e3 := h.frame (r13.mono (by decide)) fun a _ => m13 a
  obtain ⟨t4, s4, p4, r4, m4⟩ := memo2_run t3 p3 (i := gd.pos.lf3.val) (j := gd.pos.lf2.val) (by omega) (by omega) ((r13 _ (by decide)).trans a12)
    ((r13 _ (by decide)).trans a13) e3.m2
  have r14 := r13.trans r4 (c := [.x5, .x6, .x7, .x28, .x29]) (by decide) (by decide)
  have m14 : ∀ a, t4.getMem a = s.getMem a := fun a => (m4 a).trans (m13 a)
  rw [f2, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val by omega, show (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val by omega] at p4
  refine ⟨t4, _, ?_, ((s1.trans s2).trans s3).trans s4, ?_, r14, m14⟩
  · omega
  by_cases h2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
  · rw [if_pos h2] at p4 ⊢; exact p4
  · rw [if_neg h2] at p4 ⊢
    exact ⟨p4, fun i hi => (m14 _).trans (ho i hi), ⟨carry, rfl⟩, (r14 _ (by decide)).trans a12, (r14 _ (by decide)).trans a13⟩

/-- **One digest**: at most 88 steps and 239 cycles, hash call included. -/
theorem try_run (s : MachineState) (hpc : s.pc = mP 93) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (hb : BufAt s msg) (ht : trial < M_FTS) :
    SimRun signImage s (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 88 (fun t ans c => Verdict t t3 b3 b2 ans ∧ Env t seed msg t3 r0 trial rej b3 b2 ∧ BufAt t msg ∧ Preserves s t ∧ c.cycles ≤ 239) := by
  have limit : M_FTS = 37748736 := rfl
  obtain ⟨u, s1, p1, v5, v10, v11, v12, r1, w1, w2, m1⟩ := salt_run s hpc h.rg (by omega)
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 105 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have b1 : BufAt u msg := hb.frame fun a ha => m1 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hq : hashInput u = wireHMsg (widen (rAtM r0 trial)) msg := by
    unfold wireHMsg
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide)
    obtain ⟨t1, t2, t3⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1.trans (widen_lo _).symm, w2.trans (widen_hi _).symm, t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3]
  refine srun (m := 76) s1 ?_ le_rfl
  refine (SimRun.of_hash hf v5 hva hq).then_steps_var (M := 75) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [v12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = mP 106 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have s2 := m_steps 106 1 t106 (by decide) z hzp trivial
  have p2 : (t106.res.toState z).pc = SG_PC_check_hmsg := rfl
  have q1 : (t106.res.toState z).getReg .x1 = mP 107 := rfl
  have r2 : RegsPreserved [.x1] z (t106.res.toState z) := SymState.regsPreserved rfl z _
  have m2 : ∀ a, (t106.res.toState z).getMem a = z.getMem a := fun a => rfl
  generalize t106.res.toState z = y at *
  have rY : RegsPreserved bClob s y := fun r hr => by
    rw [r2.mono (c₂ := bClob) (by decide) r hr, hzr, r1.mono (c₂ := bClob) (by decide) r hr]
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s y := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2, hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have eY : Env y seed msg t3 r0 trial rej b3 b2 := h.frame rY fun a ha => mY a (by
    have hR : RODATA_LO = 0xfffa70 := rfl
    have hM : RO_MS = 0xffe7f0 := rfl
    have h0 : RO_R0 = 0xffe4f0 := rfl
    unfold Prot at ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have bY : BufAt y msg := hb.frame fun a ha => mY a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have oY : HoutAt y ans := fun i hi => by
    rw [m2]; interval_cases i
    exacts [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  obtain ⟨x, k, cyc, hk, hcyc, s3, ⟨p3, r3, m3⟩, hd⟩ := checkHmsg_spec codeAt_SG_check_hmsg y p2 ans eY.fx.ro oY
  rw [q1] at p3
  have m3' : ∀ a, x.getMem a = y.getMem a := fun a => m3 a (by simp)
  obtain ⟨t, k', hk', s4, hV, r4, m4⟩ := verdict_run x (p3.trans (by decide)) (eY.frame (r3.mono (by decide)) fun a _ => m3' a) ans (fun i hi => (m3' _).trans (oY i hi)) hd
  have r34 := r3.trans r4 (c := bClob) (by decide) (by decide)
  have m34 : ∀ a, t.getMem a = y.getMem a := fun a => (m4 a).trans (m3' a)
  refine ⟨_, _, t, ?_, (s2.trans s3).trans s4, hV, eY.frame r34 fun a _ => m34 a, bY.frame fun a _ => m34 a, ?_, ?_⟩
  · change 1 + k + k' ≤ 75; omega
  · intro a ha; rw [m34, mY a (by simp; omega)]
  · change 12 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (widen (rAtM r0 trial)) msg).blocks + (1 + cyc + k')) ≤ 239
    rw [blocks_wireHMsg]; unfold ORACLE_QUERY_RISCV_CYCLES; omega

end ShrincsGolfCandidate.S2769.Machine.SgTop

end E1SignTopTry

section E1SignTopAtt

/-! # Lane S0: one attempt, and the memo of failed leaves -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t131 := symRun {} (mC 131 13) (mP 131) 60
shrincs_block t144 := symRun {} (mC 144 3) (mP 144) 60
shrincs_block t147 := symRun {} (mC 147 2) (mP 147) 60
shrincs_block t149 := symRun {} (mC 149 7) (mP 149) 60
shrincs_block t187 := symRun {} (mC 187 3) (mP 187) 60
shrincs_block t190 := symRun {} (mC 190 2) (mP 190) 60
shrincs_block t192 := symRun {} (mC 192 1) (mP 192) 60

/-! ### Before the attempt -/

/-- Salt, leaves and the quotient of the top sibling are stored; then `decode_hmsg_fields` is called. -/
theorem pre_run (s : MachineState) (hpc : s.pc = mP 131) {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64)
    (hT : TopAt s t3) {a b : Nat} (ha : a < 412) (h12 : s.getReg .x12 = BitVec.ofNat 64 a) (h13 : s.getReg .x13 = BitVec.ofNat 64 b) :
    ∃ t k, k ≤ 23 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_decode_hmsg_fields ∧ t.getReg .x1 = mP 156 ∧ t.getReg .x12 = BitVec.ofNat 64 a ∧
      t.getReg .x13 = BitVec.ofNat 64 b ∧ t.getReg .x24 = BitVec.ofNat 64 a ∧ t.getReg .x25 = BitVec.ofNat 64 b ∧ t.getMem ADDR_R97 = saltLo r0 trial ∧
      t.getMem (ADDR_R97 + 8#64) = saltHi r0 trial ∧ W2At t ADDR_CARRY (authTopStrip (topSib t3 a)).1 ∧ RegsPreserved bClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 : Steps signImage s 13 13 (t131.res.toState s) := m_steps 131 13 t131 (by decide) s hpc (by simp [Result.obligs, t131.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES])
  have p1 : (t131.res.toState s).pc = if a / 256 = 0 then mP 144 else mP 147 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 147 else mP 144) = _
    rw [h12, bv_shr_ofNat_eq a 8 (by omega)]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show a / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved bClob s (t131.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1060, 0x1070)] s (t131.res.toState s) := SymState.memEqOutside s _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t131.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have w1 : (t131.res.toState s).getMem ADDR_R97 = saltLo r0 trial := by
    change s.getReg .x8 + s.getReg .x18 = _
    rw [h.x8, h.x18]; exact e1
  have w2 : (t131.res.toState s).getMem (ADDR_R97 + 8#64) = saltHi r0 trial := by rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  have q1 : (t131.res.toState s).getReg .x24 = BitVec.ofNat 64 a := h12
  have q2 : (t131.res.toState s).getReg .x25 = BitVec.ofNat 64 b := h13
  generalize t131.res.toState s = u at *
  have hx21 : u.getReg .x21 = 0x1380#64 := (r1 _ (by decide)).trans h.x21
  have hT' : TopAt u t3 := ⟨(m1 _ (by decide)).trans hT.1, (m1 _ (by decide)).trans hT.2.1, ⟨(m1 _ (by decide)).trans hT.2.2.1.1, (m1 _ (by decide)).trans hT.2.2.1.2⟩,
    ⟨(m1 _ (by decide)).trans hT.2.2.2.1, (m1 _ (by decide)).trans hT.2.2.2.2⟩⟩
  obtain ⟨v, k, hk, s2, p2, g6, g7, r2, m2⟩ : ∃ v k, k ≤ 3 ∧ Steps signImage u k k v ∧ v.pc = mP 149 ∧
      v.getReg .x6 = BitVec.ofNat 64 (authTopStrip (topSib t3 a)).1 ∧ v.getReg .x7 = BitVec.ofNat 64 ((authTopStrip (topSib t3 a)).1 / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7] u v ∧ ∀ x, v.getMem x = u.getMem x := by
    rw [topStrip t3 ha]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0] at p1 ⊢
      refine ⟨_, 3, le_rfl, m_steps 144 3 t144 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligs, t144.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 32#64) = _
        rw [hx21]; exact hT'.2.2.2.1
      · change u.getMem (u.getReg .x21 + 40#64) = _
        rw [hx21]; exact hT'.2.2.2.2
    · rw [if_neg h0] at p1 ⊢
      refine ⟨_, 2, by decide, m_steps 147 2 t147 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligs, t147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 16#64) = _
        rw [hx21]; exact hT'.2.2.1.1
      · change u.getMem (u.getReg .x21 + 24#64) = _
        rw [hx21]; exact hT'.2.2.1.2
  have s3 : Steps signImage v 7 7 (t149.res.toState v) := m_steps 149 7 t149 (by decide) v p2 (by simp [Result.obligs, t149.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES])
  have m3 : MemEqOutside [(0x1090, 0x10a0)] v (t149.res.toState v) := SymState.memEqOutside v _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t149.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have r3 : RegsPreserved bClob v (t149.res.toState v) := SymState.regsPreserved rfl v _
  have q3 : v.getReg .x24 = BitVec.ofNat 64 a := (r2 _ (by decide)).trans q1
  have q4 : v.getReg .x25 = BitVec.ofNat 64 b := (r2 _ (by decide)).trans q2
  refine ⟨t149.res.toState v, _, ?_, (s1.trans s2).trans s3, rfl, rfl, q3, q4, q3, q4, ?_, ?_, ⟨g6, g7⟩, ?_, fun x hx => ?_⟩
  · omega
  · rw [m3 _ (by decide), m2, w1]
  · rw [m3 _ (by decide), m2, w2]
  · exact (r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (fun _ h => h)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [m3 x (by simpa using hx.2), m2, m1 x (by simpa using hx.1)]

/-! ### After a failed attempt -/

/-- Where the loop stands after a failed attempt. -/
def Cont (t : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop :=
  if rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS then t.pc = mP 195 else t.pc = mP 93 ∧ Env t seed msg t3 r0 (trial + 1) (rej + 1) b3 b2 ∧ BufAt t msg

/-- `sg_rej_inc`. -/
theorem inc_run (s : MachineState) (hpc : s.pc = mP 187) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 17 ∧ Steps signImage s k k t ∧ Preserves s t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
  have limit : M_FTS = 37748736 := rfl
  have e1 : s.getReg .x20 + 1#64 = BitVec.ofNat 64 (rej + 1) := by rw [h.rg.x20]; exact bv_ofNat_add ..
  have s1 : Steps signImage s 3 3 (t187.res.toState s) := m_steps 187 3 t187 (by decide) s hpc trivial
  have p1 : (t187.res.toState s).pc = if rej + 1 > REJ_CAP then mP 195 else mP 190 := by
    change (if (25#64).ult (s.getReg .x20 + 1#64) then mP 195 else mP 190) = _
    rw [e1, bv_ult_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hc : rej + 1 > REJ_CAP
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
    · rw [if_neg hc, if_neg (by rw [decide_eq_true_eq]; exact hc)]
  have q20 : (t187.res.toState s).getReg .x20 = BitVec.ofNat 64 (rej + 1) := e1
  have r1 : RegsPreserved [.x5, .x20] s (t187.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t187.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t187.res.toState s = u at *
  unfold Cont
  by_cases hc : rej + 1 > REJ_CAP
  · rw [if_pos hc] at p1
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, fun a _ => m1 a, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : Steps signImage u 2 2 (t190.res.toState u) := m_steps 190 2 t190 (by decide) u p1 trivial
  have p2 : (t190.res.toState u).pc = if trial + 1 < M_FTS then mP 81 else mP 192 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 81 else mP 192) = _
    rw [e2, r1 _ (by decide), h.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    by_cases h' : trial + 1 < M_FTS
    · rw [if_pos h', if_pos (decide_eq_true h')]
    · rw [if_neg h', if_neg (by rw [decide_eq_true_eq]; exact h')]
  have q18 : (t190.res.toState u).getReg .x18 = BitVec.ofNat 64 (trial + 1) := e2
  have r2 : RegsPreserved [.x18] u (t190.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (t190.res.toState u).getMem a = u.getMem a := fun a => rfl
  generalize t190.res.toState u = v at *
  by_cases h' : trial + 1 < M_FTS
  swap
  · rw [if_neg h'] at p2
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inr h')]
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps 192 1 t192 (by decide) v p2 trivial), fun a _ => (m2 a).trans (m1 a), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS) from fun h => h.elim hc fun h => h h')]
  have m12 : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have fv := h.fx.frame fun a _ => m12 a
  obtain ⟨w, s3, p3, b3', r3, m3⟩ := prep_run v p2 msg fv.ms
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have keep : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → w.getMem a = s.getMem a := fun a ha => by
    rw [m3 a (by unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m12]
  have reg : ∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10, Reg.x18, Reg.x20] → w.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r3 r (by simp [hr]), r2 r (by simp [hr]), r1 r (by simp [hr])]
  refine ⟨w, 17, le_rfl, (s1.trans s2).trans s3, fun a ha => (m3 a (by simp; omega)).trans (m12 a), p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23⟩

theorem pre_run_cold (s : MachineState) (hpc : s.pc = mP 131) {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} (h : Regs s t3 r0 trial rej) (ht : trial < 2 ^ 64)
    (hT : TopAt s t3) {a b : Nat} (ha : a < 412) (h12 : s.getReg .x12 = BitVec.ofNat 64 a) (h13 : s.getReg .x13 = BitVec.ofNat 64 b) :
    ∃ t k, k ≤ 23 ∧ HybridSafe.ColdSteps s k k t ∧ t.pc = SG_PC_decode_hmsg_fields ∧ t.getReg .x1 = mP 156 ∧ t.getReg .x12 = BitVec.ofNat 64 a ∧
      t.getReg .x13 = BitVec.ofNat 64 b ∧ t.getReg .x24 = BitVec.ofNat 64 a ∧ t.getReg .x25 = BitVec.ofNat 64 b ∧ t.getMem ADDR_R97 = saltLo r0 trial ∧
      t.getMem (ADDR_R97 + 8#64) = saltHi r0 trial ∧ W2At t ADDR_CARRY (authTopStrip (topSib t3 a)).1 ∧ RegsPreserved bClob s t ∧
      MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s t := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 : HybridSafe.ColdSteps s 13 13 (t131.res.toState s) := m_steps_cold 131 13 t131 (by decide) s hpc (by simp [Result.obligsSafe, t131.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have p1 : (t131.res.toState s).pc = if a / 256 = 0 then mP 144 else mP 147 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then mP 147 else mP 144) = _
    rw [h12, bv_shr_ofNat_eq a 8 (by omega)]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show a / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved bClob s (t131.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1060, 0x1070)] s (t131.res.toState s) := SymState.memEqOutside s _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t131.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have w1 : (t131.res.toState s).getMem ADDR_R97 = saltLo r0 trial := by
    change s.getReg .x8 + s.getReg .x18 = _
    rw [h.x8, h.x18]; exact e1
  have w2 : (t131.res.toState s).getMem (ADDR_R97 + 8#64) = saltHi r0 trial := by rw [saltHi, ← e2, ← h.x8, ← h.x18, ← h.x9]; rfl
  have q1 : (t131.res.toState s).getReg .x24 = BitVec.ofNat 64 a := h12
  have q2 : (t131.res.toState s).getReg .x25 = BitVec.ofNat 64 b := h13
  generalize t131.res.toState s = u at *
  have hx21 : u.getReg .x21 = 0x1380#64 := (r1 _ (by decide)).trans h.x21
  have hT' : TopAt u t3 := ⟨(m1 _ (by decide)).trans hT.1, (m1 _ (by decide)).trans hT.2.1, ⟨(m1 _ (by decide)).trans hT.2.2.1.1, (m1 _ (by decide)).trans hT.2.2.1.2⟩,
    ⟨(m1 _ (by decide)).trans hT.2.2.2.1, (m1 _ (by decide)).trans hT.2.2.2.2⟩⟩
  obtain ⟨v, k, hk, s2, p2, g6, g7, r2, m2⟩ : ∃ v k, k ≤ 3 ∧ HybridSafe.ColdSteps u k k v ∧ v.pc = mP 149 ∧
      v.getReg .x6 = BitVec.ofNat 64 (authTopStrip (topSib t3 a)).1 ∧ v.getReg .x7 = BitVec.ofNat 64 ((authTopStrip (topSib t3 a)).1 / 2 ^ 64) ∧
      RegsPreserved [.x6, .x7] u v ∧ ∀ x, v.getMem x = u.getMem x := by
    rw [topStrip t3 ha]
    by_cases h0 : a / 256 = 0
    · rw [if_pos h0] at p1 ⊢
      refine ⟨_, 3, le_rfl, m_steps_cold 144 3 t144 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligsSafe, t144.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 32#64) = _
        rw [hx21]; exact hT'.2.2.2.1
      · change u.getMem (u.getReg .x21 + 40#64) = _
        rw [hx21]; exact hT'.2.2.2.2
    · rw [if_neg h0] at p1 ⊢
      refine ⟨_, 2, by decide, m_steps_cold 147 2 t147 (by decide) u p1 ?_, rfl, ?_, ?_, SymState.regsPreserved rfl u _, fun x => rfl⟩
      · simp only [Result.obligsSafe, t147.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx21]; decide
      · change u.getMem (u.getReg .x21 + 16#64) = _
        rw [hx21]; exact hT'.2.2.1.1
      · change u.getMem (u.getReg .x21 + 24#64) = _
        rw [hx21]; exact hT'.2.2.1.2
  have s3 : HybridSafe.ColdSteps v 7 7 (t149.res.toState v) := m_steps_cold 149 7 t149 (by decide) v p2 (by simp [Result.obligsSafe, t149.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have m3 : MemEqOutside [(0x1090, 0x10a0)] v (t149.res.toState v) := SymState.memEqOutside v _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t149.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have r3 : RegsPreserved bClob v (t149.res.toState v) := SymState.regsPreserved rfl v _
  have q3 : v.getReg .x24 = BitVec.ofNat 64 a := (r2 _ (by decide)).trans q1
  have q4 : v.getReg .x25 = BitVec.ofNat 64 b := (r2 _ (by decide)).trans q2
  refine ⟨t149.res.toState v, _, ?_, (s1.trans s2).trans s3, rfl, rfl, q3, q4, q3, q4, ?_, ?_, ⟨g6, g7⟩, ?_, fun x hx => ?_⟩
  · omega
  · rw [m3 _ (by decide), m2, w1]
  · rw [m3 _ (by decide), m2, w2]
  · exact (r1.trans r2 (c := bClob) (by decide) (by decide)).trans r3 (fun _ h => h) (fun _ h => h)
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [m3 x (by simpa using hx.2), m2, m1 x (by simpa using hx.1)]

theorem inc_run_cold (s : MachineState) (hpc : s.pc = mP 187) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat}
    {b2 : List (Nat × Nat)} (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25) :
    ∃ t k, k ≤ 17 ∧ HybridSafe.ColdSteps s k k t ∧ Preserves s t ∧ Cont t seed msg t3 r0 trial rej b3 b2 := by
  have limit : M_FTS = 37748736 := rfl
  have e1 : s.getReg .x20 + 1#64 = BitVec.ofNat 64 (rej + 1) := by rw [h.rg.x20]; exact bv_ofNat_add ..
  have s1 : HybridSafe.ColdSteps s 3 3 (t187.res.toState s) := m_steps_cold 187 3 t187 (by decide) s hpc (by simp [Result.obligsSafe, t187.res, Oblig.allSafe])
  have p1 : (t187.res.toState s).pc = if rej + 1 > REJ_CAP then mP 195 else mP 190 := by
    change (if (25#64).ult (s.getReg .x20 + 1#64) then mP 195 else mP 190) = _
    rw [e1, bv_ult_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hc : rej + 1 > REJ_CAP
    · rw [if_pos hc, if_pos (decide_eq_true hc)]
    · rw [if_neg hc, if_neg (by rw [decide_eq_true_eq]; exact hc)]
  have q20 : (t187.res.toState s).getReg .x20 = BitVec.ofNat 64 (rej + 1) := e1
  have r1 : RegsPreserved [.x5, .x20] s (t187.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (t187.res.toState s).getMem a = s.getMem a := fun a => rfl
  generalize t187.res.toState s = u at *
  unfold Cont
  by_cases hc : rej + 1 > REJ_CAP
  · rw [if_pos hc] at p1
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inl hc)]
    exact ⟨u, 3, by decide, s1, fun a _ => m1 a, p1⟩
  rw [if_neg hc] at p1
  have e2 : u.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [r1 _ (by decide), h.rg.x18]; exact bv_ofNat_add ..
  have s2 : HybridSafe.ColdSteps u 2 2 (t190.res.toState u) := m_steps_cold 190 2 t190 (by decide) u p1 (by simp [Result.obligsSafe, t190.res, Oblig.allSafe])
  have p2 : (t190.res.toState u).pc = if trial + 1 < M_FTS then mP 81 else mP 192 := by
    change (if (u.getReg .x18 + 1#64).ult (u.getReg .x19) then mP 81 else mP 192) = _
    rw [e2, r1 _ (by decide), h.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    by_cases h' : trial + 1 < M_FTS
    · rw [if_pos h', if_pos (decide_eq_true h')]
    · rw [if_neg h', if_neg (by rw [decide_eq_true_eq]; exact h')]
  have q18 : (t190.res.toState u).getReg .x18 = BitVec.ofNat 64 (trial + 1) := e2
  have r2 : RegsPreserved [.x18] u (t190.res.toState u) := SymState.regsPreserved rfl u _
  have m2 : ∀ a, (t190.res.toState u).getMem a = u.getMem a := fun a => rfl
  generalize t190.res.toState u = v at *
  by_cases h' : trial + 1 < M_FTS
  swap
  · rw [if_neg h'] at p2
    simp only [if_pos (show rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS from Or.inr h')]
    exact ⟨_, 6, by decide, (s1.trans s2).trans (m_steps_cold 192 1 t192 (by decide) v p2 (by simp [Result.obligsSafe, t192.res, Oblig.allSafe])), fun a _ => (m2 a).trans (m1 a), rfl⟩
  rw [if_pos h'] at p2
  simp only [if_neg (show ¬ (rej + 1 > REJ_CAP ∨ ¬ trial + 1 < M_FTS) from fun h => h.elim hc fun h => h h')]
  have m12 : ∀ a, v.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have fv := h.fx.frame fun a _ => m12 a
  obtain ⟨w, s3, p3, b3', r3, m3⟩ := prep_run_cold v p2 msg fv.ms
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have keep : ∀ a : Word, Prot a.toNat ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 → w.getMem a = s.getMem a := fun a ha => by
    rw [m3 a (by unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m12]
  have reg : ∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10, Reg.x18, Reg.x20] → w.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r3 r (by simp [hr]), r2 r (by simp [hr]), r1 r (by simp [hr])]
  refine ⟨w, 17, le_rfl, (s1.trans s2).trans s3, fun a ha => (m3 a (by simp; omega)).trans (m12 a), p3, ⟨h.fx.frame fun a ha => keep a (Or.inl ha), h.m3.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)),
    h.m2.frame (by decide) fun a h1 h2 => keep a (Or.inr (by omega)), ?_⟩, b3'⟩
  exact ⟨(reg _ (by decide)).trans h.rg.x2, (reg _ (by decide)).trans h.rg.x8, (reg _ (by decide)).trans h.rg.x9, (r3 _ (by decide)).trans q18, (reg _ (by decide)).trans h.rg.x19,
    (r3 _ (by decide)).trans ((r2 _ (by decide)).trans q20), (reg _ (by decide)).trans h.rg.x21, (reg _ (by decide)).trans h.rg.x22, (reg _ (by decide)).trans h.rg.x23⟩


end ShrincsGolfCandidate.S2769.Machine.SgTop

end E1SignTopAtt
