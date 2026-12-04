import ShrincsGolfCandidate.BigRung.M.Ver.VTreePack

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (CB Reaches)

structure Input where
  src : MachineState
  tree : ℕ
  idx : ℕ
  gc : ℕ
  ht : tree < 4
  hi : idx < 2^39
  hc : gc < 512
  z0 : src.getMem 176 = 0
  z1 : src.getMem 184 = 0

def Input.base (d : Input) (g : ℕ) := D (Spec.wordAF 0 d.gc g d.idx)
def Input.tag (d : Input) (g tag : ℕ) := bor (d.base g) (D tag)

theorem Input.tagval (d : Input) {g tag : ℕ} (hg : g < 8) (ht : tag < 256) :
    (d.tag g tag).toNat = Spec.wordAF tag d.gc g d.idx := tagged d.hi d.hc hg ht

def saved : Reg → Bool | .x1 | .x2 | .x4 | .x8 | .x9 => true | _ => false
def fixedReg : Reg → Bool | .x18 | .x19 | .x20 => true | r => saved r

structure Head (d : Input) (xs : List (BitVec 129)) (g u : ℕ) (s : MachineState) : Prop where
  savedRegs : ∀ r, saved r = true → s.getReg r = d.src.getReg r
  frame : ∀ a, visible a → ¬ Buffer.gb.inside a → ¬ Buffer.fb.inside a → s.getMem a = d.src.getMem a
  gc : s.getReg .x18 = D d.gc
  group : s.getReg .x19 = D g
  base : s.getReg .x20 = d.base g
  cur : s.getReg .x14 = D (slot d.tree u)
  bit : s.getReg .x15 = D (bitpos d.tree u)
  tag : s.getMem 576 = d.tag 0 10
  packed : Packed .fb xs s
  len : xs.length = g
  bound : g ≤ 7

instance (b : Buffer) (a : Word) : Decidable (b.inside a) := by unfold Buffer.inside; infer_instance
instance (a : Word) : Decidable (visible a) := by unfold visible; infer_instance

theorem Head.high {d xs g u s} (h : Head d xs g u s) (a : Word) (ha : 1280 ≤ a.toNat) : s.getMem a = d.src.getMem a :=
  h.frame a (high_visible _ (by omega)) (by change ¬ (512 ≤ a.toNat ∧ a.toNat < 576); omega)
    (by change ¬ (576 ≤ a.toNat ∧ a.toNat < 704); omega)

theorem Head.pads {d xs g u s} (h : Head d xs g u s) : s.getMem 176 = 0 ∧ s.getMem 184 = 0 :=
  ⟨(h.frame _ (by decide) (by decide) (by decide)).trans d.z0, (h.frame _ (by decide) (by decide) (by decide)).trans d.z1⟩

structure Pass (s t : MachineState) : Prop where
  reg : ∀ r, fixedReg r = true → t.getReg r = s.getReg r
  mem : ∀ a, visible a → ¬ Buffer.gb.inside a → t.getMem a = s.getMem a

theorem Head.move {d xs g u s t u'} (h : Head d xs g u s) (p : Pass s t)
    (cur : t.getReg .x14 = D (slot d.tree u')) (bit : t.getReg .x15 = D (bitpos d.tree u')) : Head d xs g u' t := by
  refine ⟨fun r hr => (p.reg r (by cases r <;> first | contradiction | rfl)).trans (h.savedRegs _ hr),
    fun a ha gb fb => (p.mem a ha gb).trans (h.frame a ha gb fb), (p.reg _ rfl).trans h.gc,(p.reg _ rfl).trans h.group,
    (p.reg _ rfl).trans h.base,cur,bit,(p.mem 576 (by decide) (by decide)).trans h.tag,
    h.packed.copy (by change xs.length ≤ 7; rw [h.len]; exact h.bound) ?_, h.len, h.bound⟩
  intro a ha; exact p.mem a (Buffer.vis ha) (by have := ha.1; change 576 ≤ a.toNat at this; change ¬ (_ ∧ a.toNat < 576); omega)

theorem Delta.pass {s t rs ms} (h : Delta s t rs ms)
    (hr : ∀ r, fixedReg r = true → overlay s.getReg rs r = s.getReg r)
    (hm : ∀ a, ¬ Buffer.gb.inside a → overlay s.getMem ms a = s.getMem a) : Pass s t := by
  exact ⟨fun r hh => (h.reg r (by cases r <;> first | contradiction | rfl)).trans (hr _ hh),
    fun a ha hg => (h.mem a ha).trans (hm a hg)⟩

theorem Head.same {d xs g u s t} (h : Head d xs g u s) (p : Delta s t [] []) : Head d xs g u t :=
  h.move (p.pass (fun _ _ => rfl) (fun _ _ => rfl)) ((p.reg _ rfl).trans h.cur) ((p.reg _ rfl).trans h.bit)

theorem Buffer.outside_writes (b : Buffer) (f : Word → Word) {i : ℕ} (hi : i < b.size) (v : BitVec 129) (bm a : Word)
    (out : ¬ b.inside a) : overlay f (b.writes i v bm) a = f a := by
  obtain ⟨l,h,_,_,_⟩ := b.layout i hi
  have ne {k : Word} (ok : b.inside k) : a ≠ k := fun eq => out (eq ▸ ok)
  simp only [Buffer.writes,overlay, if_neg (ne b.bm_inside), if_neg (ne h), if_neg (ne l)]

theorem Packed.noWrite {b xs s t rs} (h : Packed b xs s) (hn : xs.length ≤ b.size) (delta : Delta s t rs []) : Packed b xs t :=
  h.copy hn (fun a ha => delta.mem a (Buffer.vis ha))

theorem nextSlot (tree u : ℕ) : D (slot tree u) + 16 = D (slot tree (u+1)) := by
  change D (slot tree u) + D 16 = _; rw [← BitVec.ofNat_add]; unfold slot; congr 1 <;> omega

theorem nextBit (tree u : ℕ) : D (bitpos tree u) + 1 = D (bitpos tree (u+1)) := by
  change D (bitpos tree u) + D 1 = _; rw [← BitVec.ofNat_add]; rfl

theorem nextBase (d : Input) (g : ℕ) : d.base g + 1048576 = d.base (g+1) := by
  change D _ + D 1048576 = D _; rw [← BitVec.ofNat_add]; congr 1; unfold Spec.wordAF; omega

theorem branchNe {image : Image} (H : Hash) (s : MachineState) {r : Reg} {e : BitVec 13} {entry : Word}
    {start yes no i limit : ℕ} (fetch : fetch image s = some (.base (.BNE r .x6 e))) (pc : s.pc = entry+D start)
    (h1 : D start + signExtend13 e = D yes) (h2 : D start + 4 = D no)
    (reg : s.getReg r = D i) (rlim : s.getReg .x6 = D limit) (hi : i < 256) (hl : limit < 256) :
    ∃ t, Reaches H image s t 1 1 [] ∧ t.pc = (if i = limit then entry+D no else entry+D yes) ∧ Delta s t [] [] := by
  have st := Dig.DECODE.bne_steps fetch
  refine ⟨_, Reaches.of_steps st, ?_, Delta.setPC _ _⟩
  change (if _ then _ else _) = _; rw [reg,rlim,pc,BitVec.add_assoc,BitVec.add_assoc,h1,h2]
  by_cases eq : i = limit
  · simp [eq]
  · simp [eq,VLAYER.ofNat_ne (by omega : i < 2^64) (by omega : limit < 2^64) eq]

theorem shiftD (n k : ℕ) (hn : n < 2^64) (hk : k < 64) : shl (D n) (D k) = D (n*2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [VLAYER.sll_eq _ k hk,BitVec.toNat_shiftLeft,VLAYER.toNat_ofNat_lt hn,Nat.shiftLeft_eq,BitVec.toNat_ofNat]

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE
