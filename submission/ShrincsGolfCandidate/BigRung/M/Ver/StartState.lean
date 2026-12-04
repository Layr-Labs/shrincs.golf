import ShrincsGolfCandidate.BigRung.M.Ver.StartBlocks
import ShrincsGolfCandidate.BigRung.M.Ver.SigMem
import ShrincsGolfCandidate.BigRung.M.Sig.Fields
import ShrincsGolfCandidate.BigRung.M.Lib.Table

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (Reaches read128)

def Run (H : Hash) (im : Riscv.Image) (s t : MachineState) (b : ℕ) (qs : List Query) : Prop :=
  ∃ k c, Reaches H im s t k c qs ∧ k ≤ b ∧ c ≤ b

variable {H : Hash} {im : Riscv.Image} {s t u : MachineState} {b d : ℕ} {qs rs : List Query}

theorem Run.steps (h : Steps im s b b t) : Run H im s t b [] := ⟨_, _, .of_steps h, le_rfl, le_rfl⟩

theorem Run.steps' {k c : ℕ} (h : Steps im s k c t) (hk : k ≤ b) (hc : c ≤ b) : Run H im s t b [] :=
  ⟨_, _, .of_steps h, hk, hc⟩

theorem Run.cat (h : Run H im s t b qs) (g : Run H im t u d rs) : Run H im s u (b + d) (qs ++ rs) := by
  obtain ⟨_, _, r, hk, hc⟩ := h; obtain ⟨_, _, v, hl, hd⟩ := g
  exact ⟨_, _, r.trans v, Nat.add_le_add hk hl, Nat.add_le_add hc hd⟩

theorem Run.le (h : Run H im s t b qs) (hb : b ≤ d) : Run H im s t d qs := by
  obtain ⟨k, c, r, hk, hc⟩ := h; exact ⟨k, c, r, hk.trans hb, hc.trans hb⟩

def AtHalt (B : Blocks im) (ok : Bool) (t : MachineState) : Prop :=
  t.pc = B.entry + 276 ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = if ok then 0 else 1

def Finish (B : Blocks im) (H : Hash) (s : MachineState) (b : ℕ) (p : Spec.Prog Bool) : Prop :=
  ∃ t, Run H im s t b (Spec.qtrace H p) ∧ AtHalt B (Spec.eval H p) t

theorem Finish.le {B : Blocks im} {p : Spec.Prog Bool} (h : Finish B H s b p) (hb : b ≤ d) : Finish B H s d p := by
  obtain ⟨t, r, z⟩ := h; exact ⟨t, r.le hb, z⟩

theorem Finish.pre {B : Blocks im} {p : Spec.Prog Bool} (h : Run H im s t b []) (g : Finish B H t d p) :
    Finish B H s (b + d) p := by
  obtain ⟨u, r, z⟩ := g; exact ⟨u, h.cat r, z⟩

theorem Finish.bind {B : Blocks im} {α : Type} {p : Spec.Prog α} {f : α → Spec.Prog Bool}
    (h : Run H im s t b (Spec.qtrace H p)) (g : Finish B H t d (f (Spec.eval H p))) :
    Finish B H s (b + d) (p >>= f) := by
  obtain ⟨u, r, z⟩ := g
  refine ⟨u, ?_, ?_⟩
  · rw [Spec.qtrace_bind]; exact h.cat r
  · rw [Spec.eval_bind]; exact z

theorem finish_no (B : Blocks im) (hpc : s.pc = B.entry + 268) : Finish B H s 2 (pure false) := by
  obtain ⟨t, h, pc, r5, r10⟩ := B.reject s hpc; exact ⟨t, .steps h, pc, r5, r10⟩

theorem finish_yes (B : Blocks im) (hpc : s.pc = B.entry + 260) : Finish B H s 3 (pure true) := by
  obtain ⟨t, h, pc, r5, r10⟩ := B.accept s hpc; exact ⟨t, .steps h, pc, r5, r10⟩

structure Inputs where
  msg : Message
  pk : PublicKey
  sig : Sig.SignatureBytes

abbrev Inputs.init (v : Inputs) := Input.S0 v.msg v.pk v.sig

def Static (a : Word) : Prop := a.toNat < 128 ∨ 232 ≤ a.toNat ∧ a.toNat < 256 ∨
  312 ≤ a.toNat ∧ a.toNat < 320 ∨ 352 ≤ a.toNat ∧ a.toNat < 384 ∨
  776 ≤ a.toNat ∧ a.toNat < 832 ∨ 1232 ≤ a.toNat ∧ a.toNat < 1280 ∨ 2048 ≤ a.toNat

instance (a : Word) : Decidable (Static a) := by unfold Static; infer_instance

def Live (a : Word) : Prop := Static a ∨ a = 176 ∨ a = 184

/-- `mem`: the static memory is the initial memory with the table setup routine's writes (`Lib.tabMem`). -/
structure Keep (v : Inputs) (t : MachineState) : Prop where
  sp : t.getReg .x2 = W Rv.DATA.base
  mem : ∀ a, Static a → t.getMem a = Lib.tabMem v.init a
  cb : t.getMem 176 = 0 ∧ t.getMem 184 = 0

variable {v : Inputs}

theorem Keep.start (v : Inputs) {t : MachineState} (sp : t.getReg .x2 = W Rv.DATA.base)
    (mem : ∀ a, t.getMem a = Lib.tabMem v.init a) : Keep v t :=
  ⟨sp, fun a _ => mem a,
    by rw [mem, Lib.tabMem_low _ _ (by decide)]; exact Input.mem_zero _ _ _ _ (by decide) (by decide),
    by rw [mem, Lib.tabMem_low _ _ (by decide)]; exact Input.mem_zero _ _ _ _ (by decide) (by decide)⟩

theorem Keep.move (h : Keep v s) (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ a, Static a → t.getMem a = s.getMem a) (cb : t.getMem 176 = 0 ∧ t.getMem 184 = 0) : Keep v t :=
  ⟨sp.trans h.sp, fun a ha => (mem a ha).trans (h.mem a ha), cb⟩

theorem Keep.frame (h : Keep v s) (sp : t.getReg .x2 = s.getReg .x2)
    (mem : ∀ a, Live a → t.getMem a = s.getMem a) : Keep v t :=
  h.move sp (fun a ha => mem a (.inl ha)) ⟨(mem _ (.inr (.inl rfl))).trans h.cb.1, (mem _ (.inr (.inr rfl))).trans h.cb.2⟩

theorem Keep.same (h : Keep v s) (f : Same s t) : Keep v t := h.frame f.1 (fun a _ => f.2 a)

theorem Keep.pc (h : Keep v s) (pc : Word) : Keep v (s.setPC pc) := h.same ⟨rfl, fun _ => rfl⟩

theorem Keep.loaded (h : Keep v s) : Image.Loaded s := by
  intro j hj; rw [h.mem _ (by right; right; right; right; right; right; change 2048 ≤ (16776288 + 8*j) % 2^64; omega)]
  obtain ⟨tail, zero, _⟩ := Image.initial_tail .verify (by decide) (v.msg, v.pk, v.sig)
  exact Lib.tabMem_loaded _ tail zero j hj

/-- Below the table the static memory is the initial memory. -/
theorem Keep.low (h : Keep v s) (a : Word) (ha : Static a) (hb : a.toNat < Rv.DATA.base) :
    s.getMem a = v.init.getMem a := (h.mem a ha).trans (Lib.tabMem_low _ a hb)

theorem Keep.fields (h : Keep v s) {flat : Spec.SigFlat} (hu : Spec.unpack v.sig = some flat) : Sig.Fields s flat :=
  ((Sig.verify_sigWords v.msg v.pk v.sig).congr (fun a ha => h.low a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha.1))))))
    (by have := ha.2; simp only [Rv.SIG, Rv.DATA] at this ⊢; omega))).fields hu

theorem Keep.pk (h : Keep v s) : read128 s 64 = v.pk := by
  rw [← Sig.verify_pk128 v.msg v.pk v.sig]; unfold read128
  rw [h.low _ (by decide) (by decide), h.low _ (by decide) (by decide)]

theorem Keep.zero (h : Keep v s) (a : Word) (ha : Static a) (lo : 80 ≤ a.toNat) (hi : a.toNat < 2048) :
    s.getMem a = 0 := (h.low a ha (by simp only [Rv.DATA]; omega)).trans (Input.mem_zero _ _ _ a lo hi)

theorem Keep.nb (h : Keep v s) : s.getMem 232 = 0 ∧ s.getMem 240 = 0 ∧ s.getMem 248 = 0 :=
  ⟨h.zero _ (by decide) (by decide) (by decide), h.zero _ (by decide) (by decide) (by decide), h.zero _ (by decide) (by decide) (by decide)⟩

theorem Keep.hn {ans : BitVec 256} (h : Keep v s) (p : Lib.HN.Post ans s t) : Keep v t := by
  apply h.frame (p.regs _ (by decide)); intro a ha; apply p.frame
  change ¬(200 ≤ a.toNat ∧ a.toNat < 232)
  rcases ha with ha|rfl|rfl <;> first | decide | unfold Static at ha; omega

theorem Keep.layer {i : Fin 4} (h : Keep v s) (p : VLAYER.Post H i s t) : Keep v t := by
  apply h.move (p.regs _ (by decide)) _ ⟨p.z176, p.z184⟩; intro a ha; apply p.frame
  change ¬((320 ≤ a.toNat ∧ a.toNat < 352) ∨ (192 ≤ a.toNat ∧ a.toNat < 232) ∨
    (128 ≤ a.toNat ∧ a.toNat < 192) ∨ (832 ≤ a.toNat ∧ a.toNat < 1232) ∨ (1352 ≤ a.toNat ∧ a.toNat < 1384))
  unfold Static at ha; omega

theorem Keep.preLayer (h : Keep v s) (i : Fin 4) (hx : s.getReg .x10 = W i)
    (hi : (s.getMem 1280).toNat < 2 ^ 39) (hl : (s.getReg .x1).toNat % 2 = 0) : VLAYER.Pre i s := by
  refine ⟨hx, h.sp, h.loaded, hi, ⟨?_, ?_, ?_, ?_⟩, h.nb, h.cb, ?_, hl⟩
  all_goals first | exact h.zero _ (by decide) (by decide) (by decide) | skip
  intro j hj; have atj : (W (1232 + 8*j)).toNat = 1232 + 8*j := Dig.UTUPLE.toNat_W (by omega)
  apply h.zero
  · unfold Static; rw [atj]; omega
  · rw [atj]; omega
  · rw [atj]; omega

theorem getD_fn {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (d : α) :
    (List.ofFn f).getD j.val d = f j := by simp [List.getD_eq_getElem?_getD]

end ShrincsGolfCandidate.BigRung.M.Ver.Start
