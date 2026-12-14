import ShrincsGolfCandidate.S2795.Machine.Base

/-! Concrete boot traces. Each block of the trace is checked by the existing symbolic
executor. Only a branch with a resolved destination may continue the trace. -/
namespace ShrincsGolfCandidate.S2769.Machine.BootTrace
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def stepPC (p : Word) (i : Nat) := p + BitVec.ofNat 64 (4*i)

def walk (code : List (BitVec 32)) (p : Word) : Nat → Nat → SymState → Option Result
  | 0, _, _ => none
  | fuel+1, i, st =>
    if i < code.length then
      match symRunAux {} (code.drop i) (stepPC p i) 128 st with
      | some r =>
        if r.st.obl.isEmpty then
          match r.pc with
          | .c v =>
            let j := (v.toNat - p.toNat) / 4
            if j = 0 ∨ code.length ≤ j then some r
            else if v = stepPC p j then
              match walk code p fuel j r.st with
              | some t => some {t with steps := r.steps + t.steps, cycles := r.cycles + t.cycles}
              | none => none
            else none
          | _ => none
        else none
      | none => none
    else none

theorem walk_sound {img : Image} {code : List (BitVec 32)} {p : Word}
    (hcode : CodeAt img p code) (s : MachineState) (fuel i : Nat) (st : SymState) (out : Result)
    (hw : walk code p fuel i st = some out) :
    Steps img (st.toState s (stepPC p i)) out.steps out.cycles (out.toState s) := by
  induction fuel generalizing i st out with
  | zero => simp [walk] at hw
  | succ fuel ih =>
    rw [walk] at hw
    split at hw <;> try contradiction
    rename_i hi
    split at hw <;> try contradiction
    rename_i r hr
    split at hw <;> try contradiction
    rename_i ho
    have hc : CodeAt img (stepPC p i) (code.drop i) := by
      have h := CodeAt.sub hcode i (code.length - i) (by omega)
      rw [← List.length_drop, List.take_length] at h
      exact h
    have steps := (symRunAux_sound {} img s _ _ _ _ _ hr hc (by
      have h : r.st.obl = [] := by simpa using ho
      simp [h])).1
    split at hw <;> try contradiction
    rename_i v hv
    dsimp only at hw
    split at hw
    · cases hw
      exact steps
    split at hw <;> try contradiction
    rename_i hp
    split at hw <;> try contradiction
    rename_i t ht
    cases hw
    have h := ih _ _ _ ht
    have he : r.toState s = r.st.toState s (stepPC p ((v.toNat - p.toNat) / 4)) := by
      unfold Result.toState
      rw [hv]; exact congrArg (r.st.toState s) hp
    rw [he] at steps
    exact steps.trans h

def entry (a v : Word) : Addr × E := (⟨none,a⟩,.c v)
def seed (src dst b0 b1 b2 : Word) : SymState :=
  ⟨(RegFile.init.set .x2 (.c src)).set .x3 (.c dst),
    [entry src b0, entry (src+8) b1, entry (src+16) b2], []⟩

theorem seed_eq (s : MachineState) {src dst b0 b1 b2 p : Word}
    (pc : s.pc = p) (h2 : s.getReg .x2 = src) (h3 : s.getReg .x3 = dst)
    (e0 : s.getMem src = b0) (e1 : s.getMem (src+8) = b1) (e2 : s.getMem (src+16) = b2) :
    (seed src dst b0 b1 b2).toState s p = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact h2.symm | exact h3.symm
  · funext a
    change (if a = src then b0 else if a = src + 8 then b1 else if a = src + 16 then b2 else s.getMem a) = s.getMem a
    split_ifs with h k l
    · subst a; exact e0.symm
    · subst a; exact e1.symm
    · subst a; exact e2.symm
    · rfl
  · exact pc.symm

def outputs (dst : Nat) (ws : List Word) : SymMem :=
  ((List.range ws.length).map fun i => entry (BitVec.ofNat 64 (dst+8*i)) (ws.getD i 0)).reverse

def fixedRange (lo hi : Nat) (ws : SymMem) : Bool :=
  ws.all fun w => match w with
    | (⟨none,a⟩,.c _) => decide (lo ≤ a.toNat ∧ a.toNat < hi)
    | _ => false

theorem outside {lo hi : Nat} {ws : SymMem} (h : fixedRange lo hi ws = true)
    (s : MachineState) (tail : SymMem) (a : Word) (ha : a.toNat < lo ∨ hi ≤ a.toNat) :
    memEval s (ws ++ tail) a = memEval s tail a := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [fixedRange, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨b, k⟩, e⟩ := x
    cases b <;> cases e <;> try cases h.1
    next v =>
      have hk : lo ≤ k.toNat ∧ k.toNat < hi := of_decide_eq_true h.1
      change (if a = k then v else memEval s (xs ++ tail) a) = _
      rw [if_neg (by intro he; subst k; omega), ih h.2]

def readOut : SymMem → Word → Option Word
  | [], _ => none
  | (⟨none,b⟩,.c x) :: xs, a => if a = b then some x else readOut xs a
  | _ :: _, _ => none

theorem inside {ws : SymMem} (s : MachineState) (tail : SymMem) (a v : Word)
    (h : readOut ws a = some v) : memEval s (ws ++ tail) a = v := by
  induction ws with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨⟨b, k⟩, e⟩ := x
    cases b <;> cases e <;> try cases h
    next w =>
      change (if a = k then some w else readOut xs a) = _ at h
      change (if a = k then w else memEval s (xs ++ tail) a) = _
      split at h
      · rename_i he; rw [if_pos he]; exact Option.some.inj h
      · rename_i he; rw [if_neg he]; exact ih h

end ShrincsGolfCandidate.S2769.Machine.BootTrace

namespace ShrincsGolfCandidate.S2769.Machine.BootTrace
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 16000

def Frames (s t : MachineState) (lo hi : Nat) :=
  ∀ a : Word, a.toNat < lo ∨ hi ≤ a.toNat → t.getMem a = s.getMem a

def DataAt (s : MachineState) (dst : Nat) (ws : List Word) (n : Nat) :=
  ∀ i < n, s.getMem (BitVec.ofNat 64 (dst+8*i)) = ws.getD i 0

/-- Boot code may also run from short islands between other routines. -/
abbrev Pieces := List (Word × List (BitVec 32))

def Installed (img : Image) : Pieces → Prop
  | [] => True
  | (p, c) :: xs => CodeAt img p c ∧ Installed img xs

def seek (pc : Word) : Pieces → Option (List (BitVec 32))
  | [] => none
  | (p, xs) :: more =>
    let i := (pc.toNat-p.toNat)/4
    if i < xs.length ∧ pc = stepPC p i then some (xs.drop i) else seek pc more

theorem seek_sound {img : Image} {parts : Pieces} {pc : Word} {xs : List (BitVec 32)}
    (hc : Installed img parts) (eq : seek pc parts = some xs) : CodeAt img pc xs := by
  induction parts with
  | nil => cases eq
  | cons x tail ih =>
    obtain ⟨p, code⟩ := x
    rw [Installed] at hc
    rw [seek] at eq
    split at eq
    · rename_i h
      obtain ⟨hi,hp⟩ := h
      have a := CodeAt.sub hc.1 ((pc.toNat-p.toNat)/4) (code.length - (pc.toNat-p.toNat)/4) (by omega)
      rw [← List.length_drop, List.take_length, Option.some.inj eq] at a
      exact (congrArg (fun q => CodeAt img q xs) hp.symm).mp a
    · exact ih hc.2 eq

def follow (parts : Pieces) (restart exitPC : Word) : Nat → Word → SymState → Option Result
  | 0, _, _ => none
  | n+1, pc, st =>
    match seek pc parts with
    | none => none
    | some code =>
      match symRunAux {} code pc 128 st with
      | some r =>
        if r.st.obl.isEmpty then
          match r.pc with
          | .c v =>
            if v = restart ∨ v = exitPC then some r
            else match follow parts restart exitPC n v r.st with
              | some t => some {t with steps := r.steps + t.steps, cycles := r.cycles + t.cycles}
              | none => none
          | _ => none
        else none
      | none => none

theorem follow_sound {img : Image} {parts : Pieces} {restart exitPC : Word}
    (hcode : Installed img parts) (s : MachineState) (fuel : Nat) (pc : Word) (st : SymState) (out : Result)
    (hw : follow parts restart exitPC fuel pc st = some out) :
    Steps img (st.toState s pc) out.steps out.cycles (out.toState s) := by
  induction fuel generalizing pc st out with
  | zero => simp [follow] at hw
  | succ fuel ih =>
    rw [follow] at hw
    split at hw <;> try contradiction
    rename_i code he
    split at hw <;> try contradiction
    rename_i r hr
    split at hw <;> try contradiction
    rename_i ho
    have steps := (symRunAux_sound {} img s _ _ _ _ _ hr (seek_sound hcode he) (by
      have h : r.st.obl = [] := by simpa using ho
      simp [h])).1
    split at hw <;> try contradiction
    rename_i v hv
    split at hw
    · cases hw
      exact steps
    split at hw <;> try contradiction
    rename_i t ht
    cases hw
    have h := ih _ _ _ ht
    have heq : r.toState s = r.st.toState s v := by
      unfold Result.toState
      rw [hv]; rfl
    rw [heq] at steps
    exact steps.trans h

theorem segment {img : Image} {parts : Pieces} {pc exitPC : Word}
    (hc : Installed img parts) {src b0 b1 b2 : Word} {dst : Nat} {res : Result} {fuel : Nat}
    (hw : follow parts pc exitPC fuel pc (seed src (BitVec.ofNat 64 dst) b0 b1 b2) = some res)
    (next : Word) (n : Nat) (ws : List Word)
    (hp : res.pc = .c next)
    (h2 : res.st.regs.r2 = .c (src+24))
    (h3 : res.st.regs.r3 = .c (BitVec.ofNat 64 (dst+8*n)))
    (hm : res.st.mem = outputs dst ws ++ (seed src (BitVec.ofNat 64 dst) b0 b1 b2).mem)
    (hx : fixedRange dst (dst+8*n) (outputs dst ws) = true)
    (hi : ∀ i < n, readOut (outputs dst ws) (BitVec.ofNat 64 (dst+8*i)) = some (ws.getD i 0))
    (s : MachineState) (sp : s.pc = pc) (r2 : s.getReg .x2 = src) (r3 : s.getReg .x3 = BitVec.ofNat 64 dst)
    (e0 : s.getMem src = b0) (e1 : s.getMem (src+8) = b1) (e2 : s.getMem (src+16) = b2) :
    ∃ t, Steps img s res.steps res.cycles t ∧ t.pc = next ∧ t.getReg .x2 = src+24 ∧
      t.getReg .x3 = BitVec.ofNat 64 (dst+8*n) ∧ Frames s t dst (dst+8*n) ∧ DataAt t dst ws n := by
  have a := seed_eq s sp r2 r3 e0 e1 e2
  have h := follow_sound hc s _ _ _ _ hw
  rw [a] at h
  refine ⟨_, h, ?_, ?_, ?_, ?_, ?_⟩
  · change res.pc.eval s = next
    rw [hp]; rfl
  · change res.st.regs.r2.eval s = _
    rw [h2]; rfl
  · change res.st.regs.r3.eval s = _
    rw [h3]; rfl
  · intro addr ha
    change memEval s res.st.mem addr = _
    rw [hm, outside hx s _ _ ha]
    exact congrArg (fun st => st.getMem addr) a
  · intro i h
    change memEval s res.st.mem _ = _
    rw [hm]; exact inside s _ _ _ (hi i h)

theorem compose {s t u : MachineState} {lo mid hi : Nat}
    (a : Frames s t lo mid) (b : Frames t u mid hi) (hl : lo ≤ mid) (hh : mid ≤ hi) :
    Frames s u lo hi := fun addr h => (b addr (by omega)).trans (a addr (by omega))

theorem contig {s t : MachineState} {lo n m : Nat} {v : List Word}
    (a : DataAt s lo (v.take n) n)
    (b : DataAt t (lo + 8*n) (v.drop n) m)
    (h : Frames s t (lo + 8*n) (lo + 8*n + 8*m)) (hl : lo + 8*n ≤ 2^64) :
    DataAt t lo v (n+m) := by
  intro i hi
  by_cases q : i < n
  · rw [h _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), a i q,
      List.getD_eq_getElem?_getD, List.getElem?_take, if_pos q, List.getD_eq_getElem?_getD]
  · have e := b (i-n) (by omega)
    rw [show lo + 8*n + 8*(i-n) = lo+8*i by omega, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show n+(i-n) = i by omega] at e
    simpa only [List.getD_eq_getElem?_getD] using e

end ShrincsGolfCandidate.S2769.Machine.BootTrace
