import ShrincsGolfCandidate.Match.Machine.VfRelocRows
import ShrincsGolfCandidate.Match.Machine.VfRelocChecks1
import ShrincsGolfCandidate.Match.Machine.VfRelocChecks2
import ShrincsGolfCandidate.Match.Machine.SgReloc
import ShrincsGolfCandidate.Match.Machine.VerifyOk

section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.VfReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem b0 : batch 0 80 = true := by decide +kernel
theorem b80 : batch 80 80 = true := by decide +kernel
theorem b160 : batch 160 80 = true := by decide +kernel
theorem b240 : batch 240 80 = true := by decide +kernel
theorem b320 : batch 320 80 = true := by decide +kernel
theorem b400 : batch 400 80 = true := by decide +kernel
theorem b480 : batch 480 80 = true := by decide +kernel
theorem b560 : batch 560 80 = true := by decide +kernel
theorem b640 : batch 640 80 = true := by decide +kernel
theorem b720 : batch 720 80 = true := by decide +kernel
theorem b800 : batch 800 80 = true := by decide +kernel
theorem b880 : batch 880 80 = true := by decide +kernel
end ShrincsGolfCandidate.S2769.Machine.Survive.VfReloc
end

namespace ShrincsGolfCandidate.S2769.Machine.Survive.VfReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
local notation "St" => MachineState
open SgReloc (Pair Fact pair regOf wordAt Move Live On onCode callsLength listed listedZero matchesRom matched)
theorem everyRow (j : Nat) (h : j < 3045) : checkRow (recordAt j) = true := by
 simpa only [Nat.zero_add] using bat 0 3045 j h (batchJoin 0 80 2965 b0 (batchJoin 80 80 2885 b80 (batchJoin 160 80 2805 b160 (batchJoin 240 80 2725 b240 (batchJoin 320 80 2645 b320 (batchJoin 400 80 2565 b400 (batchJoin 480 80 2485 b480 (batchJoin 560 80 2405 b560 (batchJoin 640 80 2325 b640 (batchJoin 720 80 2245 b720 (batchJoin 800 80 2165 b800 (batchJoin 880 80 2085 b880 (batchJoin 960 80 2005 b960 (batchJoin 1040 80 1925 b1040 (batchJoin 1120 80 1845 b1120 (batchJoin 1200 80 1765 b1200 (batchJoin 1280 80 1685 b1280 (batchJoin 1360 80 1605 b1360 (batchJoin 1440 80 1525 b1440 (batchJoin 1520 80 1445 b1520 (batchJoin 1600 80 1365 b1600 (batchJoin 1680 80 1285 b1680 (batchJoin 1760 80 1205 b1760 (batchJoin 1840 80 1125 b1840 (batchJoin 1920 80 1045 b1920 (batchJoin 2000 80 965 b2000 (batchJoin 2080 80 885 b2080 (batchJoin 2160 80 805 b2160 (batchJoin 2240 80 725 b2240 (batchJoin 2320 80 645 b2320 (batchJoin 2400 80 565 b2400 (batchJoin 2480 80 485 b2480 (batchJoin 2560 80 405 b2560 (batchJoin 2640 80 325 b2640 (batchJoin 2720 80 245 b2720 (batchJoin 2800 80 165 b2800 (batchJoin 2880 80 85 b2880 b2960)))))))))))))))))))))))))))))))))))))
structure Holds (r : Row) (s t : St) : Prop where
 p : s.pc = r.p
 q : t.pc = r.tgt
 ram : s.mem = t.mem
 eq : ∀ a, r.eq a = true → s.getReg a = t.getReg a
 fs : ∀ z ∈ r.fs, (s.getReg z.1,t.getReg z.1) = z.2
 cs : ∀ z ∈ r.cs, t.getReg z.1 = z.2
 ds : ∀ z ∈ r.ds, s.getReg z.1 = t.getReg z.2.1 + z.2.2
 xs : ∀ z ∈ r.xs, s.getReg z.1 = t.getReg z.2
 slots : ∀ z ∈ r.slots, s.mem (s.getReg .x2 + z.2) = t.getReg z.1
def Rel (k : Nat) (s t : St) := ∃ j, j < 3045 ∧ (recordAt j).bud ≤ k ∧ Holds (recordAt j) s t
variable {s t : St} {r : Row}
theorem Holds.val (h : Holds r s t) {a x} (e : r.val a = some x) :
    (s.getReg a,t.getReg a) = x := by
 unfold Row.val at e
 split at e
 · rename_i ha; subst a; cases e; rfl
 · obtain ⟨z,g,rfl⟩ := Option.map_eq_some_iff.mp e
   have ha := List.find?_some g
   simp only [decide_eq_true_eq] at ha
   rw [← ha]
   exact h.fs z (List.mem_of_find?_eq_some g)
theorem Holds.get (h : Holds r s t) {a x} (e : r.get a = some x) :
    (a.eval s,a.eval t) = x := by
 cases a with
 | reg => exact h.val e
 | imm => cases e; rfl
 | pc => cases e; exact Prod.ext h.p h.q
theorem Holds.same (h : Holds r s t) {a} (e : r.same a = true) : a.eval s = a.eval t := by
 cases a with
 | reg a => exact h.eq a e
 | imm => rfl
 | pc => cases e
theorem Holds.cross (h : Holds r s t) {a b} (ok : r.cross a b = true) :
 s.getReg a = t.getReg b := by
 simp only [Row.cross,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
 rcases ok with (⟨rfl,e⟩|e)|⟨⟨rfl,h1,h2⟩,e⟩
 · exact h.eq _ e
 · exact h.xs _ e
 · exact (h.eq _ e).trans ((h.cs _ h1).trans (h.cs _ h2).symm)
theorem Holds.carry (h : Holds r s t) {n d e m} {u w : St}
 (ok : r.carry n d e m = true) (v : m.valid s u)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (g : ∀ k, e ≠ k → w.getReg k = t.getReg k) :
 ∀ z ∈ n.slots, u.mem (u.getReg .x2 + z.2) = w.getReg z.1 := by
 intro z hz
 have test := List.all_eq_true.mp ok z hz
 simp only [Bool.and_eq_true,decide_eq_true_eq] at test
 obtain ⟨⟨hd,he⟩,test⟩ := test
 rw [g _ he,l _ hd]
 cases m with
 | clear => contradiction
 | keep =>
   change u.mem = s.mem at v
   rw [v]
   exact h.slots _ (of_decide_eq_true test)
 | store k a b o =>
   simp only [Bool.and_eq_true,decide_eq_true_eq] at test
   obtain ⟨⟨rfl,rfl⟩,test⟩ := test
   change u.mem = (s.setMem (s.getReg .x2+o) (s.getReg b)).mem at v
   rw [v]
   split at test
   · rename_i eq
     simp only [MachineState.setMem,eq,beq_self_eq_true,if_true]
     exact h.cross test
   · rename_i ne
     have neq : s.getReg .x2 + z.2 ≠ s.getReg .x2 + o := by
       intro eq; exact ne (add_left_cancel eq)
     simp only [MachineState.setMem,beq_iff_eq,neq,if_false]
     exact h.slots _ (of_decide_eq_true test)
theorem Holds.changed (h : Holds r s t) {m aux j p q d e g eq v shift} {u w : St}
 (ok : r.changed m aux j p q d e g eq v shift = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem) (changeOK : m.valid s u)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x)
 (sh : ∀ x, d ≠ .x0 → shift = some x → u.getReg d = w.getReg (if eq then r.hint else g) + x) (save : ∀ x, aux = some x → w.getReg e = x) : Rel r.cap u w := by
 simp only [Row.changed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨carry,hj⟩,hp⟩,hq⟩,hm⟩,he⟩,hw⟩,hh⟩ := ok
 let bb := recordAt j
 have keep {x} (hx : has bb.key x = true) {k} (hk : (!has r.key k) = true)
    (e : bb.key = r.key) : k ≠ x := by
   rw [e] at hx
   rintro rfl
   simp [hx] at hk
 have other : (∀ z ∈ bb.fs, (u.getReg z.1,w.getReg z.1) = z.2) ∧
   (∀ z ∈ bb.cs, w.getReg z.1 = z.2) ∧
   (∀ z ∈ bb.ds, u.getReg z.1 = w.getReg z.2.1 + z.2.2) ∧
   (∀ z ∈ bb.xs, u.getReg z.1 = w.getReg z.2) := by
  simp only [Bool.or_eq_true] at hh
  rcases hh with fast|slow
  · simp only [Bool.and_eq_true,beq_iff_eq] at fast
    obtain ⟨⟨eq,hd⟩,he⟩ := fast
    change bb.key = r.key at eq
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      unfold Row.fs at hz
      have hk := (List.mem_filter.mp hz).2
      have h1 := hk
      rw [l _ (keep h1 hd eq),n _ (keep h1 he eq)]
      apply h.fs z
      unfold Row.fs
      rw [eq] at hz
      exact hz
    · intro z hz
      unfold Row.cs at hz
      have hk := (List.mem_filter.mp hz).2
      have h1 := hk
      rw [n _ (keep h1 he eq)]
      apply h.cs z
      unfold Row.cs
      rw [eq] at hz
      exact hz
    · intro z hz
      unfold Row.ds at hz
      have hk := (List.mem_filter.mp hz).2
      simp only [Bool.and_eq_true] at hk
      obtain ⟨h1,h2⟩ := hk
      rw [l _ (keep h1 hd eq),n _ (keep h2 he eq)]
      apply h.ds z
      unfold Row.ds
      rw [eq] at hz
      exact hz
    · intro z hz
      unfold Row.xs at hz
      have hk := (List.mem_filter.mp hz).2
      simp only [Bool.and_eq_true] at hk
      obtain ⟨h1,h2⟩ := hk
      rw [l _ (keep h1 hd eq),n _ (keep h2 he eq)]
      apply h.xs z
      unfold Row.xs
      rw [eq] at hz
      exact hz
  · simp only [Bool.and_eq_true] at slow
    obtain ⟨⟨⟨hf,hc⟩,hs⟩,hx⟩ := slow
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      have x := List.all_eq_true.mp hf z hz
      split at x
      · rename_i e
        simp only [Bool.and_eq_true,decide_eq_true_eq] at x
        rw [e]
        simpa only [x.1.2] using put _ x.1.1 x.2
      · rename_i e
        obtain ⟨ne,y⟩ := of_decide_eq_true x
        rw [l _ (Ne.symm e),n _ (Ne.symm ne)]
        exact h.fs z y
    · intro z hz
      have x := List.all_eq_true.mp hc z hz
      split at x
      · rename_i e1
        rw [e1]
        rcases of_decide_eq_true x with ⟨hd,hg,hv⟩|hx
        · rw [← hg]
          exact congrArg Prod.snd (put _ hd hv)
        · exact save _ hx
      · rename_i e1
        rw [n _ (Ne.symm e1)]
        exact h.cs z (of_decide_eq_true x)
    · intro z hz
      have x := List.all_eq_true.mp hs z hz
      split at x
      · rename_i hd
        obtain ⟨ne,hg,hv⟩ := of_decide_eq_true x
        rw [hd,hg]
        exact sh _ ne hv
      · rename_i hd
        obtain ⟨he,hz'⟩ := of_decide_eq_true x
        rw [l _ (Ne.symm hd),h.ds _ hz']
        rcases he with e0|ne
        · by_cases h0 : z.2.1 = .x0
          · rw [h0]; rfl
          rw [n _ (e0 ▸ Ne.symm h0 : e ≠ z.2.1)]
        · rw [n _ (Ne.symm ne)]
    · intro z hz
      have x := List.all_eq_true.mp hx z hz
      split at x
      · rename_i h1
        simp only [Bool.and_eq_true,decide_eq_true_eq] at x
        rw [h1,x.2.2]
        exact same x.2.1 x.1
      · rename_i h1
        obtain ⟨ne,y⟩ := of_decide_eq_true x
        rw [l _ (Ne.symm h1),n _ (Ne.symm ne)]
        exact h.xs z y
 refine ⟨j,hj.1,hj.2,a.trans hp.symm,b.trans hq.symm,c,?_,other.1,other.2.1,other.2.2.1,other.2.2.2,h.carry carry changeOK l n⟩
 · intro k hk
   by_cases kd : d = k
   · subst k
     by_cases z : d = .x0
     · subst d; rfl
     have y : eq = true ∧ g = d := by simpa [hk,z] using he
     rw [same z y.1,y.2]
   by_cases z : k = .x0
   · subst k; rfl
   have ke : e ≠ k := by
     rintro rfl
     simp [hk,z,Ne.symm kd] at hw
   rw [l k kd,n k ke]
   apply h.eq
   have e : d.toNat ≠ k.toNat := fun x => kd (Reg.toNat_inj x)
   have bit := congrArg (fun x : Nat => x.testBit k.toNat) hm
   simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,e,decide_false,Bool.or_false] at bit
   simp only [Row.eq,Bool.or_eq_true] at hk ⊢
   exact hk.imp_right fun v => by simpa [v] using bit
theorem Holds.transfer (h : Holds r s t) {aux j p q d e g eq v shift} {u w : St}
 (ok : r.transfer aux j p q d e g eq v shift = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem ∧ u.mem = s.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x)
 (sh : ∀ x, d ≠ .x0 → shift = some x → u.getReg d = w.getReg (if eq then r.hint else g) + x) (save : ∀ x, aux = some x → w.getReg e = x) : Rel r.cap u w :=
 h.changed (m:=.keep) ok a b c.1 c.2 l n same put sh save
theorem Holds.eff (h : Holds r s t) {j p q d e g eq v shift} {u w : St}
 (ok : r.eff j p q d e g eq v shift = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem ∧ u.mem = s.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x)
 (sh : ∀ x, d ≠ .x0 → shift = some x → u.getReg d = w.getReg (if eq then r.hint else g) + x) : Rel r.cap u w := by
 exact h.transfer (aux:=none) ok a b c l n same put sh (by simp)
theorem Holds.effect (h : Holds r s t) {j p q d e g eq v} {u w : St}
 (ok : r.effect j p q d e g eq v = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem ∧ u.mem = s.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x) : Rel r.cap u w := by
 exact h.eff (shift:=none) ok a b c l n same put (by simp)
theorem Holds.post (h : Holds r s t) {j p q d eq v} {u w : St}
 (ok : r.post j p q d eq v = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem ∧ u.mem = s.mem)
 (keep : ∀ k, d ≠ k → u.getReg k = s.getReg k ∧ w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg d)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg d) = x) : Rel r.cap u w :=
 h.effect ok a b c (fun k y => (keep k y).1) (fun k y => (keep k y).2) same put
theorem Holds.write (h : Holds r s t) {j p q d eq v} {x y : Word}
 (ok : r.post j p q d eq v = true) (same : eq = true → x = y)
 (put : ∀ z, v = some z → (x,y) = z) :
 Rel r.cap ((s.setReg d x).setPC p) ((t.setReg d y).setPC q) := by
 apply h.post ok rfl rfl
 · cases d <;> exact ⟨h.ram,rfl⟩
 · intro k e
   simp only [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ e,and_self]
 · intro e v
   rw [MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setReg_eq e,
     MachineState.getReg_setReg_eq e,same v]
 · intro z e v
   rw [MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setReg_eq e,
     MachineState.getReg_setReg_eq e]
   exact put z v
theorem Holds.frame (h : Holds r s t) {j p q} {u w : St}
 (ok : r.post j p q .x0 true none = true)
 (a : u.pc = p) (b : w.pc = q) (c : u.mem = w.mem ∧ u.mem = s.mem)
 (f : u.regs = s.regs) (g : w.regs = t.regs) : Rel r.cap u w :=
 h.post ok a b c (fun k _ => by simp [MachineState.getReg,f,g])
   (fun e => (e rfl).elim) (fun _ e => (e rfl).elim)

theorem Holds.changedFrame (h : Holds r s t) {m} {u w : St}
 (ok : r.changed m none r.a (r.p+4) (r.tgt+4) .x0 .x0 .x0 true none none = true)
 (a : u.pc = r.p+4) (b : w.pc = r.tgt+4) (c : u.mem = w.mem)
 (f : u.regs = s.regs) (g : w.regs = t.regs) (v : m.valid s u) : Rel r.cap u w :=
 h.changed ok a b c v (fun k _ => by simp [MachineState.getReg,f])
  (fun k _ => by simp [MachineState.getReg,g]) (fun e => (e rfl).elim)
  (fun _ e => (e rfl).elim) (fun _ e => (e rfl).elim) (by simp)
theorem Holds.alu (h : Holds r s t) {d op a b}
 (ok : r.go (.alu d op a b) (some (.alu d op a b)) = true) :
 Rel r.cap ((s.setReg d (op.eval (a.eval s) (b.eval s))).setPC (r.p+4))
     ((t.setReg d (op.eval (a.eval t) (b.eval t))).setPC (r.tgt+4)) := by
 have put : ∀ z, ((r.get a).bind fun x => (r.get b).map (combine op x)) = some z →
     (op.eval (a.eval s) (b.eval s),op.eval (a.eval t) (b.eval t)) = z := by
   intro z e
   obtain ⟨x,hx,hz⟩ := Option.bind_eq_some_iff.mp e
   obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
   rw [← h.get hx,← h.get hy]; rfl
 simp only [Row.go,Bool.and_eq_true] at ok
 refine h.write ok.2 ?_ put
 simp only [Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq]
 rintro (⟨l,g⟩|⟨z,e,y⟩)
 · rw [h.same l,h.same g]
 · rw [← put z e] at y
   exact y

theorem Holds.src (h : Holds r s t) {a b} (ok : r.src a b = true) :
 a.eval s = b.eval t := by
 cases a <;> cases b <;> simp only [Row.src,beq_iff_eq,Src.eval] at ok ⊢ <;>
   first | contradiction | exact h.cross ok | exact ok
theorem Holds.copy (h : Holds r s t) {d e} (ok : r.copy d e = true) (x : Word) :
 Rel r.cap ((s.setReg d x).setPC (r.p+4)) ((t.setReg e x).setPC (r.tgt+4)) := by
 simp only [Row.copy,Bool.and_eq_true,decide_eq_true_eq] at ok
 apply h.effect ok.2 rfl rfl
 · have mem (s : St) (k : Reg) : (s.setReg k x).mem = s.mem := by cases k <;> rfl
   simp only [MachineState.setPC,mem,h.ram,and_self]
 · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
 · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
 · intro ne _
   simp only [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,
     MachineState.getReg_setReg_eq ok.1.2]
 · simp
theorem Holds.drop (h : Holds r s t) {d op a b} (ok : r.drop d op a b = true) :
 Rel r.cap ((s.setReg d (op.eval (a.eval s) (b.eval s))).setPC (r.p+4)) t := by
 have go {x : Word} {eq v}
     (test : r.effect r.a (r.p+4) r.tgt d .x0 r.hint eq v = true)
     (same : eq = true → x = t.getReg r.hint)
     (put : ∀ z, v = some z → (x,t.getReg r.hint) = z) :
     Rel r.cap ((s.setReg d x).setPC (r.p+4)) t := by
   apply h.effect test rfl h.q
   · cases d <;> exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · intro ne y
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne];exact same y
   · intro z ne y
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne];exact put z y
 simp only [Row.drop] at ok
 split at ok
 · split at ok
   · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨⟨⟨⟨rfl,z⟩,x⟩,y⟩,e⟩ := ok
     apply go e _ (by simp)
     intro _
     simp only [Src.eval,BinOp.eval,h.cross x,h.cross y,h.cs _ z,BitVec.or_zero]
   · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨⟨⟨rfl,z⟩,x⟩,e⟩ := ok
     apply go e _ (by simp)
     intro _
     simp [Src.eval,BinOp.eval,h.cross x,h.cs _ z]
   · contradiction
 split at ok
 · exact go ok (by simp) (by simp)
 simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨rfl,rfl⟩,ok⟩ := ok
 change Rel r.cap ((s.setReg d (a.eval s + 0#64)).setPC (r.p+4)) t
 rw [BitVec.add_zero]
 cases a with
 | pc => contradiction
 | reg x =>
   simp only [Bool.and_eq_true] at ok
   exact go ok.2 (fun _ => h.cross ok.1) (by simp)
 | imm x =>
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   have y : t.getReg r.hint = x := congrArg Prod.snd (h.val ok.1)
   refine go ok.2 (fun _ => y.symm) ?_
   intro z e
   split at e
   · rw [y];exact Option.some.inj e
   · contradiction
theorem Holds.go (h : Holds r s t) {m u v}
 (ok : r.go m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 cases m with
 | jal d o =>
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   simp only [Row.go] at ok
   split at ok
   · rename_i e
     simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨rfl,a⟩ := ok
     exact .inl ⟨e,h.frame a rfl h.q ⟨h.ram,rfl⟩ rfl rfl⟩
   · rename_i e
     split at ok
     · rename_i d' off
       simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
       obtain ⟨rfl,a⟩ := ok
       refine .inr ⟨by simpa using e,_,_,rfl,?_,h.write a (x:=r.p+4) (y:=r.tgt+4)
         (fun z => by rw [eq_of_beq z]) (fun _ z => Option.some.inj z)⟩
       simp only [Micro.exec,h.q]
     · contradiction
 | branch op a b o =>
   simp only [Row.go] at ok
   split at ok
   · rename_i op' a' b' off
     simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
     obtain ⟨⟨⟨⟨⟨c,⟨rfl,rfl,rfl⟩⟩,ha⟩,hb⟩,l⟩,g⟩ := ok
     simp only [Micro.exec,h.eq _ ha,h.eq _ hb,h.p,Option.some.injEq] at ex
     subst u
     refine .inr ⟨c,_,_,rfl,rfl,?_⟩
     rw [h.q]
     split
     · exact h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl
     · exact h.frame l rfl rfl ⟨h.ram,rfl⟩ rfl rfl
   · contradiction
 | alu d op a b =>
   have saved := ok
   simp only [Row.go,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨c,rfl⟩,_⟩ := ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨c,_,_,rfl,rfl,?_⟩
   rw [h.q]
   exact h.alu saved
 | jalr d a o =>
   simp only [Row.go,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,Option.any_eq_true] at ok
   obtain ⟨⟨c,rfl⟩,x,e,g⟩ := ok
   rw [← h.val e] at g
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨c,_,_,rfl,rfl,?_⟩
   rw [h.q]
   exact h.write g (fun z => by rw [eq_of_beq z]) (fun _ z => Option.some.inj z)
 | load k d a o =>
   simp only [Row.go,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨c,rfl⟩,ha,g⟩ := ok
   simp only [Micro.exec,h.p] at ex
   split at ex
   · rename_i valid
     cases ex
     refine .inr ⟨c,_,_,rfl,?_,h.write g (fun _ => rfl) (by simp)⟩
     have rd : ∀ x, k.read t x = k.read s x := by
       intro x; cases k <;> simp [LoadKind.read,MachineState.getWord32,MachineState.getHalfword,
         MachineState.getByte,MachineState.getMem,h.ram]
     simp only [Micro.exec,h.q,← h.eq _ ha,valid,if_true,rd]
   · contradiction
 | store k a b o =>
   simp only [Row.go,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨c,rfl⟩,⟨ha,hb⟩,g⟩ := ok
   simp only [Micro.exec,h.p] at ex
   split at ex
   · rename_i valid
     cases ex
     refine .inr ⟨c,_,(k.write t (s.getReg a+o) (s.getReg b)).setPC (r.tgt+4),rfl,?_,
       h.changedFrame (m:=.store k a b o) g rfl rfl ?_ ?_ ?_ rfl⟩
     · simp only [Micro.exec,h.q,← h.eq _ ha,← h.eq _ hb,valid,if_true]
     · cases k <;> simp [StoreKind.write,MachineState.setWord32,MachineState.setHalfword,
         MachineState.setByte,MachineState.setMem,MachineState.setPC,MachineState.getMem,h.ram]
     · cases k <;> rfl
     · cases k <;> rfl
   · contradiction

theorem Holds.addr (h : Holds r s t) {a x o u} (ha : r.addr a x o u = true) :
 s.getReg a + o = t.getReg x + u := by
 simp only [Row.addr,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
 rcases ha with (⟨rfl,hx⟩|hz)|⟨he,hc⟩
 · rw [h.cross hx]
 · have q : s.getReg a = t.getReg x + (u-o) := h.ds _ hz
   rw [q,BitVec.add_assoc,BitVec.sub_add_cancel]
 · simp only [List.any_eq_true,decide_eq_true_eq] at hc
   obtain ⟨y,hy,rfl,hh⟩ := hc
   have e : t.getReg x = y.2+o-u := h.cs _ hh
   rw [h.eq _ he,h.cs _ hy,e,BitVec.sub_add_cancel]
theorem Holds.alt (h : Holds r s t) {m u v}
 (ok : r.alt m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.alt.eq_def] at ok
 split at ok
 · rename_i c
   split at ok
   · simp only [Micro.exec,h.p,Option.some.injEq] at ex
     subst u
     exact .inl ⟨c,h.drop ok⟩
   · contradiction
 rename_i c
 have nc : r.cut = false := by simpa using c
 split at ok
 · rename_i d op a b e op' x y
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨rfl,ha⟩,hb⟩,g⟩ := ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q,h.src ha,h.src hb]
   exact h.copy g _
 · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨⟨rfl,ha⟩,hb⟩,l⟩,g⟩ := ok
   simp only [Micro.exec,h.cross ha,h.cross hb,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   split
   · exact h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl
   · exact h.frame l rfl rfl ⟨h.ram,rfl⟩ rfl rfl
 · rename_i k d a o k' e x u'
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨rfl,ha⟩,g⟩ := ok
   simp only [Micro.exec,h.p] at ex
   split at ex
   · rename_i valid
     cases ex
     refine .inr ⟨nc,_,_,rfl,?_,h.copy g _⟩
     have rd : ∀ x, k.read t x = k.read s x := by
       intro x; cases k <;> simp [LoadKind.read,MachineState.getWord32,MachineState.getHalfword,
         MachineState.getByte,MachineState.getMem,h.ram]
     simp only [Micro.exec,h.q,← h.addr ha,valid,if_true,rd]
   · contradiction
 · rename_i k a b o k' x y u'
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨rfl,ha⟩,hb⟩,g⟩ := ok
   simp only [Micro.exec,h.p] at ex
   split at ex
   · rename_i valid
     cases ex
     refine .inr ⟨nc,_,(k.write t (s.getReg a+o) (s.getReg b)).setPC (r.tgt+4),rfl,?_,
       h.changedFrame (m:=.store k a b o) g rfl rfl ?_ ?_ ?_ rfl⟩
     · simp only [Micro.exec,h.q,← h.addr ha,← h.cross hb,valid,if_true]
     · cases k <;> simp [StoreKind.write,MachineState.setWord32,MachineState.setHalfword,
         MachineState.setByte,MachineState.setMem,MachineState.setPC,MachineState.getMem,h.ram]
     · cases k <;> rfl
     · cases k <;> rfl
   · contradiction

 · contradiction

theorem Holds.known (h : Holds r s t) {a b op z}
 (ok : ((r.get a).bind fun x => (r.get b).map (combine op x)) = some z) :
 op.eval (a.eval s) (b.eval s) = z.1 := by
 obtain ⟨x,hx,hz⟩ := Option.bind_eq_some_iff.mp ok
 obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
 rw [← h.get hx,← h.get hy];rfl
theorem Holds.more (h : Holds r s t) {m u v}
 (ok : r.more m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.more.eq_def] at ok
 split at ok
 · rename_i c
   left
   refine ⟨c,?_⟩
   split at ok
   · rename_i k d a o
     simp only [Micro.exec,h.p] at ex
     split at ex
     · cases ex
       apply h.effect ok rfl h.q
       · cases d <;> exact ⟨h.ram,rfl⟩
       · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
       · intros; rfl
       · simp
       · simp
     · contradiction
   · rename_i d a o
     simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
     obtain ⟨rfl,x,hx,g⟩ := ok
     have y : s.getReg a = x.1 := congrArg Prod.fst (h.val hx)
     simp only [Micro.exec,y,Option.some.injEq] at ex
     subst u
     exact h.frame g rfl h.q ⟨h.ram,rfl⟩ rfl rfl
   · rename_i d op a b
     simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨z,hz,hc,g⟩ := ok
     simp only [Micro.exec,h.p,Option.some.injEq] at ex
     subst u
     apply h.effect g rfl h.q
     · cases d <;> exact ⟨h.ram,rfl⟩
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · intro ne _
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,h.known hz]
       exact (h.cs _ hc).symm
     · simp
   · contradiction
 rename_i c
 have nc : r.cut = false := by simpa using c
 split at ok
 · rename_i d op a b e op' x y
   simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
   obtain ⟨⟨⟨⟨hd,he,rfl⟩,ha⟩,hb⟩,z,hz,g⟩ := ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q,← h.src ha,← h.src hb,h.known hz]
   apply h.effect g rfl rfl
   · have mem (s : St) (k : Reg) : (s.setReg k z.1).mem = s.mem := by cases k <;> rfl
     simp only [MachineState.setPC,mem,h.ram,and_self]
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp only [MachineState.getReg_setPC,MachineState.getReg_setReg_eq hd,
       MachineState.getReg_setReg_eq he,implies_true]
   · intro w _ hw
     rw [MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setReg_eq hd,
       MachineState.getReg_setReg_eq he]
     exact Option.some.inj hw
 · contradiction
theorem Holds.extra (h : Holds r s t) {m u v}
 (ok : r.extra m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.extra.eq_def,Bool.and_eq_true,Bool.not_eq_true'] at ok
 obtain ⟨nc,ok⟩ := ok
 split at ok
 · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   have f : s.getReg .x3 = 4096 := congrArg Prod.fst (h.val ok.1)
   have g : t.getReg .x3 = 4096 := congrArg Prod.snd (h.val ok.1)
   simp only [Micro.exec,h.p,Option.some.injEq,Src.eval,BinOp.eval,f] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   simp only [Src.eval,BinOp.eval,g]
   exact h.write ok.2 (by simp) (fun _ e => Option.some.inj e)
 · rename_i op x y a op' x' y' b
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨⟨co,hx⟩,hy⟩,l⟩,g⟩ := ok
   have z : op'.eval (t.getReg x') (t.getReg y') = !(op.eval (t.getReg x') (t.getReg y')) := by
     rcases co with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [CmpOp.eval,bne]
   simp only [Micro.exec,h.p,h.cross hx,h.cross hy,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q,z]
   cases op.eval (t.getReg x') (t.getReg y')
   · exact h.frame l rfl rfl ⟨h.ram,rfl⟩ rfl rfl
   · exact h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl
 · contradiction
theorem Holds.fold (h : Holds r s t) {m u v}
 (ok : r.fold m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.fold.eq_def] at ok
 split at ok
 · rename_i c
   left
   refine ⟨c,?_⟩
   have step {d : Reg} {x p y : Word} {a : Reg}
    (ok : r.eff r.a p r.tgt d .x0 a false none (some y) = true)
    (e : x = t.getReg a + y) :
    Rel r.cap ((s.setReg d x).setPC p) t := by
     apply h.eff ok rfl h.q
     · cases d <;> exact ⟨h.ram,rfl⟩
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · simp
     · simp
     · intro z ne hz
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,e,Option.some.inj hz]; rfl
   split at ok
   · simp only [Micro.exec,h.p,Option.some.injEq] at ex
     subst u
     exact step ok (by change _ = 0#64 + _; rw [BitVec.zero_add])
   · rename_i d a o
     simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨⟨rfl,hx,hy⟩,g⟩ := ok
     have eq : target (s.getReg a) o = (recordAt r.a).p := by
       have z : s.getReg a = 0 + ((recordAt r.a).p-o) := h.ds _ hx
       rw [z,hy]
     unfold target at eq
     simp only [Micro.exec,eq,Option.some.injEq] at ex
     subst u
     exact h.frame g rfl h.q ⟨h.ram,rfl⟩ rfl rfl
   · rename_i d a o
     simp only [Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true] at ok
     simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq] at ex
     subst u
     rcases ok with (⟨hx,g⟩|⟨hx,g⟩)|⟨z,hz,g⟩
     · exact step g (h.addr hx)
     · exact step g (by rw [h.cross hx])
     · have eq : s.getReg a = z.1 := congrArg Prod.fst (h.val hz)
       exact step g (by change _ = 0#64 + _; rw [BitVec.zero_add,eq])
   · contradiction
 rename_i c
 have nc : r.cut = false := by simpa using c
 split at ok
 · simp only [Bool.and_eq_true] at ok
   simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval,h.addr ok.1]
   exact h.copy ok.2 _
 · rename_i d a o e u'
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨rfl,hx,hy⟩,g⟩ := ok
   have eq : target (s.getReg a) o = (recordAt r.a).p := by
     have z : s.getReg a = 0 + ((recordAt r.a).p-o) := h.ds _ hx
     rw [z,hy]
   unfold target at eq
   simp only [Micro.exec,h.p,eq,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,?_,h.write g (x:=r.p+4) (y:=r.tgt+4)
     (fun z => by rw [eq_of_beq z]) (fun _ z => Option.some.inj z)⟩
   simp only [Micro.exec,h.q]
 · contradiction

set_option maxRecDepth 12000 in
theorem Holds.roundStep (h : Holds r s t) {m u v}
 (ok : r.roundStep m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.roundStep.eq_def] at ok
 split at ok
 · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
   obtain ⟨⟨nc,rfl,hx⟩,g⟩ := ok
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval]
   apply h.eff g rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro a ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro a ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · intro x _ e; cases e
     simp only [MachineState.getReg_setPC,if_false,Bool.false_eq_true,
       MachineState.getReg_setReg_eq (show Reg.x2 ≠ .x0 by decide),h.ds _ hx]
     rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (752#64)]
     rfl
 · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
   obtain ⟨⟨⟨nc,rfl,ht⟩,hx⟩,g⟩ := ok
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,h.eq _ hx,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [Src.eval,BinOp.eval,h.q]
   apply h.eff g rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro a ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro a ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · simp
   · intro x _ e; cases e; rw [ht]; rfl
 · rename_i o
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨⟨cut,hx10⟩,hx⟩,hz⟩,g⟩ := ok
   have y : s.getReg .x10 = t.getReg .x8 + o := h.ds _ hz
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,h.eq _ hx,Option.some.injEq] at ex
   subst u
   refine .inl ⟨cut,?_⟩
   apply h.effect g rfl h.q
   · exact ⟨h.ram,rfl⟩
   · intro a ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),← y]; exact h.eq _ hx10
   · simp
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at ok
   obtain ⟨nc,x,hx,y0,hy0,g⟩ := ok
   have y := h.val hx
   have u1 : s.getReg .x7 = x.1 := congrArg Prod.fst y
   have u2 : t.getReg .x7 = x.2 := congrArg Prod.snd y
   have z : s.getReg .x0 = 0 := rfl
   have v : t.getReg .x6 = y0.2 := congrArg Prod.snd (h.val hy0)
   simp only [Micro.exec,h.p,z,u1,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q,u2,v]
   exact h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl
 · simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true] at ok
   simp only [decide_eq_true_eq] at ok
   obtain ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,nc⟩,x,hx,y,hy,g⟩ := ok
   have l : s.getReg .x6 = x.1 := congrArg Prod.fst (h.val hx)
   have m : s.getReg .x7 = y.1 := congrArg Prod.fst (h.val hy)
   have n : t.getReg .x6 = x.2 := congrArg Prod.snd (h.val hx)
   have o : t.getReg .x7 = y.2 := congrArg Prod.snd (h.val hy)
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,l,m,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [Src.eval,BinOp.eval,h.q,n,o]
   exact h.write (x:=x.1+y.1) (y:=x.2 ^^^ y.2) g (fun e => eq_of_beq e) (fun _ e => Option.some.inj e)
 · rename_i k
   simp only [Bool.and_eq_true,Option.any_eq_true] at ok
   obtain ⟨cut,x,hx,y,hy,g⟩ := ok
   have l : s.getReg .x6 = x.1 := congrArg Prod.fst (h.val hx)
   have m : t.getReg .x7 = y.2 := congrArg Prod.snd (h.val hy)
   simp only [Micro.exec,h.p,Src.eval,l,Option.some.injEq] at ex
   subst u
   refine .inl ⟨cut,?_⟩
   apply h.effect g rfl h.q
   · exact ⟨h.ram,rfl⟩
   · intro a ne;exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · simp
   · intro z _ e
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide),m]
     exact Option.some.inj e
 · contradiction
set_option maxRecDepth 12000 in
theorem Holds.special (h : Holds r s t) {m u v}
 (ok : r.special m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.special.eq_def] at ok
 split at ok
 · rename_i k v
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨⟨nc,rfl,rfl,hc⟩,hx⟩,g⟩ := ok
   have y : t.getReg .x11 = 64 := h.cs _ hc
   have x : s.getReg .x7 = 1 := h.ds _ hx
   simp only [Micro.exec,h.p,Src.eval,x,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [Src.eval,y,h.q]
   exact h.write g (fun _ => rfl) (fun _ e => Option.some.inj e)
 · rename_i k l
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨nc,hz⟩,g⟩ := ok
   have y : s.getReg .x6 = 0#64 + (r.tgt+l-k) := h.ds _ hz
   simp only [Micro.exec,h.p,Option.some.injEq,Src.eval,BinOp.eval,y,BitVec.zero_add,BitVec.sub_add_cancel] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [Src.eval,BinOp.eval,h.q]
   exact h.write g (fun _ => rfl) (fun _ e => Option.some.inj e)
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨⟨nc,h1,h2⟩,g⟩,l⟩ := ok
   have x : s.getReg .x5 = t.getReg .x25 + -1#64 := h.ds _ h1
   have y : t.getReg .x29 = 1 := h.cs _ h2
   have z : s.getReg .x0 = 0 := rfl
   have e : CmpOp.ne.eval (s.getReg .x5) (s.getReg .x0) =
       CmpOp.ne.eval (t.getReg .x25) (t.getReg .x29) := by
     rw [x,y,z]
     generalize t.getReg .x25 = a'
     simp [CmpOp.eval,bne]
     change a' + (-1#64) = 0 ↔ a' = 1
     rw [← sub_eq_add_neg,sub_eq_zero]; rfl
   simp only [Micro.exec,h.p,e,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   split
   · exact h.frame l rfl rfl ⟨h.ram,rfl⟩ rfl rfl
   · exact h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl
 · rename_i d o
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨cut,hz⟩,g⟩ := ok
   simp only [Micro.exec,h.p] at ex
   split at ex
   · cases ex
     refine .inl ⟨cut,?_⟩
     apply h.effect g rfl h.q
     · cases d <;> exact ⟨h.ram,rfl⟩
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · intro ne _
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne]
       exact h.slots _ hz
     · simp
   · contradiction
 · rename_i d k l
   simp only [Bool.and_eq_true] at ok
   simp only [Micro.exec,h.p,Option.some.injEq,Src.eval,BinOp.eval] at ex
   subst u
   refine .inl ⟨ok.1,?_⟩
   apply h.eff ok.2 rfl h.q
   · cases d <;> exact ⟨h.ram,rfl⟩
   · intro x ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · simp
   · simp
   · intro x ne hx
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,← Option.some.inj hx]
     change _ = 0#64 + _
     rw [BitVec.zero_add]
 · rename_i d a k e l _
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨nc,hz⟩,g⟩ := ok
   have y : s.getReg a = 0#64 + (r.tgt+l-k) := h.ds _ hz
   simp only [Micro.exec,h.p,Option.some.injEq,Src.eval,BinOp.eval,y,BitVec.zero_add,BitVec.sub_add_cancel] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [Src.eval,BinOp.eval,h.q]
   exact h.copy g _
 · rename_i d a b e x k
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨⟨nc,hz⟩,hx⟩,g⟩ := ok
   have y : s.getReg a = 0#64 + k := h.ds _ hz
   simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq,y,BitVec.zero_add,h.cross hx] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   simp only [Src.eval,BinOp.eval,BitVec.or_comm k]
   exact h.copy g _
 · rename_i k o
   simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
   obtain ⟨⟨nc,hz,hx⟩,g⟩ := ok
   have y : s.getReg .x1 = 4112 := h.ds _ hz
   have z : t.getReg .x3 = 4096 := congrArg Prod.snd (h.val hx)
   simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq,y] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval,z]
   exact h.write g (by simp) (fun _ e => Option.some.inj e)
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨ok.1,_,_,rfl,rfl,?_⟩
   rw [h.q]
   apply h.transfer ok.2 rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · intro x _ hx
     rw [← Option.some.inj hx]
     change r.p + 4 = 0#64 + _
     rw [BitVec.zero_add]
   · intro x hx; exact Option.some.inj hx
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨ok.1,_,_,rfl,rfl,?_⟩
   rw [h.q]
   apply h.transfer ok.2 rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · intro x _ hx
     rw [← Option.some.inj hx]
     change r.p + 4 = 0#64 + _
     rw [BitVec.zero_add]
   · intro x hx; exact Option.some.inj hx
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨ok.1,_,_,rfl,rfl,?_⟩
   rw [h.q]
   apply h.transfer ok.2 rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · intro x _ hx
     rw [← Option.some.inj hx]
     change r.p + 4 = 0#64 + _
     rw [BitVec.zero_add]
   · intro x hx; exact Option.some.inj hx
 · rename_i a b
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨ok.1,_,_,rfl,rfl,?_⟩
   rw [h.q]
   apply h.transfer ok.2 rfl rfl
   · exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · intro x _ hx
     rw [← Option.some.inj hx]
     change r.p + 4 = 0#64 + _
     rw [BitVec.zero_add]
   · intro x hx; exact Option.some.inj hx
 · rename_i y0 o a k
   simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,decide_eq_true_eq] at ok
   obtain ⟨nc,z,hz,⟨ha,hb⟩,c,hc,rfl,g⟩ := ok
   have y := h.ds z hz
   rw [ha,hb] at y
   have e : s.getReg y0 = 0#64 + z.2.2 := y
   simp only [Micro.exec,Option.some.injEq,e] at ex
   subst u
   refine .inr ⟨nc,_,t.setPC (target c.2 k),rfl,?_,h.frame g rfl rfl ⟨h.ram,rfl⟩ rfl rfl⟩
   simp only [Micro.exec,h.cs c hc]; rfl
 · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨cut,x⟩,y⟩,g⟩ := ok
   have e : s.getReg .x5 = 1 := (h.cross x).trans (h.cs _ y)
   have z : s.getReg .x0 = 0 := rfl
   simp [Micro.exec,CmpOp.eval,e,z,h.p] at ex
   subst u
   exact .inl ⟨cut,h.frame g rfl h.q ⟨h.ram,rfl⟩ rfl rfl⟩
 · simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
   obtain ⟨hc,z,hz,⟨ha,hb⟩,c,hc',he,g⟩ := ok
   have y := h.ds z hz
   rw [ha,hb] at y
   have y' : s.getReg .x1 = 0#64 + z.2.2 := y
   have e := h.cs c hc'
   rw [he] at e
   simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq,y',BitVec.zero_add] at ex
   subst u
   refine .inl ⟨hc,?_⟩
   apply h.effect g rfl h.q
   · exact ⟨h.ram,rfl⟩
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · simp
   · intro x _ hx
     rw [e]
     exact Option.some.inj hx
 · contradiction

set_option maxRecDepth 12000 in
theorem Holds.only (h : Holds r s t) {v} (ok : r.only v = true) :
 ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap s w := by
 rw [Row.only.eq_def] at ok
 split at ok
 · rename_i o
   refine ⟨_,(t.setReg .x11 (r.tgt+4)).setPC (r.tgt+o),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q]
   apply h.transfer (w:=(t.setReg .x11 (r.tgt+4)).setPC (r.tgt+o)) ok h.p rfl ⟨h.ram,rfl⟩
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx; exact Option.some.inj hx
 · rename_i o
   refine ⟨_,(t.setReg .x12 (r.tgt+4)).setPC (r.tgt+o),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q]
   apply h.transfer (w:=(t.setReg .x12 (r.tgt+4)).setPC (r.tgt+o)) ok h.p rfl ⟨h.ram,rfl⟩
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx; exact Option.some.inj hx
 · rename_i o
   refine ⟨_,(t.setReg .x19 (r.tgt+4)).setPC (r.tgt+o),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q]
   apply h.transfer (w:=(t.setReg .x19 (r.tgt+4)).setPC (r.tgt+o)) ok h.p rfl ⟨h.ram,rfl⟩
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx; exact Option.some.inj hx
 · rename_i o
   refine ⟨_,(t.setReg .x7 (r.tgt+4)).setPC (r.tgt+o),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q]
   apply h.transfer (w:=(t.setReg .x7 (r.tgt+4)).setPC (r.tgt+o)) ok h.p rfl ⟨h.ram,rfl⟩
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx; exact Option.some.inj hx
 · rename_i o
   refine ⟨_,(t.setReg .x1 (r.tgt+4)).setPC (r.tgt+o),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q]
   apply h.transfer (w:=(t.setReg .x1 (r.tgt+4)).setPC (r.tgt+o)) ok h.p rfl ⟨h.ram,rfl⟩
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx; exact Option.some.inj hx
 · rename_i o
   refine ⟨_,t.setPC (r.tgt+o),rfl,?_,h.frame ok h.p rfl ⟨h.ram,rfl⟩ rfl rfl⟩
   simp only [Micro.exec,h.q]; rfl
 · rename_i a o
   simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨z,hz,rfl,g⟩ := ok
   refine ⟨_,t.setPC (target z.2 o),rfl,?_,h.frame g h.p rfl ⟨h.ram,rfl⟩ rfl rfl⟩
   simp only [Micro.exec,h.cs z hz]; rfl
 · rename_i k l
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨hc,hv⟩,go⟩ := ok
   have eq : s.getReg .x10 = k+l := (h.cross hc).trans (congrArg Prod.snd (h.val hv))
   refine ⟨_,(t.setReg .x10 (k+l)).setPC (r.tgt+4),rfl,?_,?_⟩
   · simp only [Micro.exec,h.q,Src.eval,BinOp.eval]
   apply h.post (w:=(t.setReg .x10 (k+l)).setPC (r.tgt+4)) go h.p rfl ⟨h.ram,rfl⟩
   · intro a ne; exact ⟨rfl,MachineState.getReg_setReg_ne _ _ _ _ ne⟩
   · intro _ _; exact eq
   · simp
 · contradiction
set_option maxRecDepth 8192 in
theorem Holds.auxOnly (h : Holds r s t) {v} (ok : r.auxOnly v = true) :
 ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap s w := by
 rw [Row.auxOnly.eq_def] at ok
 split at ok
 · simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
   rename_i e a b
   rcases ok with (((⟨⟨⟨rfl,rfl,rfl⟩,hc⟩,g⟩|(⟨⟨⟨rfl,rfl,rfl⟩,hc⟩,g⟩|(⟨⟨⟨rfl,rfl,rfl⟩,hc⟩,g⟩|(⟨⟨⟨rfl,rfl,rfl⟩,hc⟩,g⟩|⟨⟨⟨rfl,rfl,rfl⟩,hc⟩,g⟩))))|⟨⟨rfl,rfl,rfl⟩,ok⟩)|⟨⟨⟨rfl,rfl,rfl,hz⟩,hc⟩,g⟩)|⟨rfl,g⟩
   ·
     refine ⟨_,(t.setReg .x13 (t.getReg .x27)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,add_zero]
     apply h.effect (w:=(t.setReg .x13 (t.getReg .x27)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   ·
     refine ⟨_,(t.setReg .x28 (t.getReg .x18)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,add_zero]
     apply h.effect (w:=(t.setReg .x28 (t.getReg .x18)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   ·
     refine ⟨_,(t.setReg .x31 (t.getReg .x19)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,add_zero]
     apply h.effect (w:=(t.setReg .x31 (t.getReg .x19)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   ·
     refine ⟨_,(t.setReg .x7 (t.getReg .x31)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,add_zero]
     apply h.effect (w:=(t.setReg .x7 (t.getReg .x31)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   ·
     refine ⟨_,(t.setReg .x27 (t.getReg .x10)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,add_zero]
     apply h.effect (w:=(t.setReg .x27 (t.getReg .x10)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   ·
     refine ⟨_,(t.setReg .x27 0).setPC (r.tgt+4),rfl,?_,?_⟩
     · have e : t.getReg .x0 = 0 := rfl
       simp only [Micro.exec,h.q,Src.eval,BinOp.eval,e,zero_add]
     apply h.transfer (w:=(t.setReg .x27 0).setPC (r.tgt+4)) ok h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · simp
     · simp
     · simp
     · intro x hx; exact Option.some.inj hx
   ·
     have e : t.getReg .x27 = 0 := h.cs _ hz
     refine ⟨_,(t.setReg .x26 (t.getReg .x1)).setPC (r.tgt+4),rfl,?_,?_⟩
     · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,e,zero_add]
     apply h.effect (w:=(t.setReg .x26 (t.getReg .x1)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
     · intros; rfl
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intro _ _; rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]; exact h.cross hc
     · simp
   · simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
     obtain ⟨z,hz,rfl,g⟩ := g
     cases b with
     | reg | pc => contradiction
     | imm k =>
       refine ⟨_,(t.setReg .x28 (z.2+k)).setPC (r.tgt+4),rfl,?_,?_⟩
       · simp only [Micro.exec,h.q,Src.eval,BinOp.eval,h.cs _ hz]
       apply h.transfer (w:=(t.setReg .x28 (z.2+k)).setPC (r.tgt+4)) g h.p rfl ⟨h.ram,rfl⟩
       · intros; rfl
       · intro x ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
       · simp
       · simp
       · simp
       · intro x hx; exact Option.some.inj hx
 · rename_i o
   simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
   obtain ⟨ha,z,hz,eq,g⟩ := ok
   have y : t.getReg .x28 = z.2 := eq ▸ h.cs _ hz
   have x : t.getReg .x10 = 4096 := h.cs _ ha
   refine ⟨_,t.setPC (if CmpOp.ne.eval z.2 4096 then r.tgt+o else r.tgt+4),rfl,?_,h.frame g h.p rfl ⟨h.ram,rfl⟩ rfl rfl⟩
   simp only [Micro.exec,h.q,x,y]
 · contradiction
def Ready (a : Image) (k : Nat) (s t : St) := Live a s ∧ Rel k s t
def Link (a b : Image) (k : Nat) (s t : St) :=
 (∃ u v l m c d j, Move a s l c u ∧ Move b t m d v ∧ l ≤ 1 ∧ m ≤ 1 ∧
   0 < l + m ∧ m ≤ d ∧ j+d ≤ k+c ∧ Ready a j u v) ∨
 (fetch a s = some (.base .ECALL) ∧ fetch b t = some (.base .ECALL) ∧
  ((s.getReg .x5 = 1 ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = s.getReg .x10 ∧ t.mem = s.mem) ∨
   (s.getReg .x5 = 0 ∧ t.getReg .x5 = 0 ∧ hashArgumentsValid s = true ∧
    hashArgumentsValid t = true ∧ hashInput t = hashInput s ∧
    ∀ ans, Ready a k (writeHash s ans) (writeHash t ans))))

def Local (a b : Image) := ∀ k s t, Ready a k s t → Link a b k s t
theorem Rel.weaken {k l} (h : Rel k s t) (le : k ≤ l) : Rel l s t := by
 obtain ⟨j,g,f,e⟩ := h
 exact ⟨j,g,f.trans le,e⟩
theorem serviceStep {a b : Image} (h : Holds r s t) (live : Live a s)
 (f : fetch a s = some (.base .ECALL)) (g : fetch b t = some (.base .ECALL))
 {k} (le : r.cap ≤ k) (c : r.service = true) : Link a b k s t := by
 refine .inr ⟨f,g,?_⟩
 simp only [Row.service,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
 have x := h.eq _ c.1
 rcases c.2 with v|⟨⟨⟨p,y⟩,z⟩,go⟩
 · have e := h.val v
   exact .inl ⟨congrArg Prod.fst e,congrArg Prod.snd e,x.symm,h.ram.symm⟩
 have p' := h.eq _ p
 have y' := h.eq _ y
 have z' := h.eq _ z
 cases live with
 | done d => exact .inl ⟨d.2,p'.symm.trans d.2,x.symm,h.ram.symm⟩
 | ord u e _ _ => rw [f] at u; cases u; exact absurd rfl (ordinaryStep_ne_ecall e)
 | hash _ zero valid tail =>
   refine .inr ⟨zero,p'.symm.trans zero,valid,?_,?_,fun v => ⟨tail v,?_⟩⟩
   · simpa only [hashArgumentsValid,x,y',z'] using valid
   · unfold hashInput
     rw [y',x]
     simp only [readBuffer,MachineState.getByte,MachineState.getMem,h.ram]
   · refine Rel.weaken ?_ le
     apply h.changedFrame (m:=.clear) go
     · exact congrArg (· + 4) h.p

     · exact congrArg (· + 4) h.q
     · simp only [writeHash,MachineState.writeWords,MachineState.setMem,MachineState.setPC,h.ram,z']
     · rfl
     · rfl
     · trivial
theorem step_preserves {a b : Image} (old : On logical 1560 a) (new : On physical 1432 b)
 (rows : ∀ j, j < 3045 → checkRow (recordAt j) = true) : Local a b := by
 rintro k s t ⟨live,j,hj,bk,h⟩
 have chk := rows j hj
 generalize recordAt j = r at h chk bk
 simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at chk
 obtain ⟨⟨hi,lo,al,lim⟩,chk⟩ := chk
 have f := old s _ hi h.p
 have g := new t _ lim (h.q.trans (congrArg (BitVec.ofNat 64) (by omega)))
 split at chk
 · rename_i i u fi gu
   rw [fi] at f
   rw [gu] at g
   split at chk

   · simp only [Bool.and_eq_true,decide_eq_true_eq] at chk
     obtain ⟨⟨pos,lim⟩,z⟩ := chk
     simp only [Bool.or_eq_true] at z
     obtain ⟨n,v,en,ex,g'⟩ := z.elim (fun a => h.only a) (fun b => h.auxOnly b)
     exact .inl ⟨s,v,0,1,0,_,r.cap,.skip,.go g ((classify_sound en t).trans ex),
       by decide,le_rfl,by decide,pos,by omega,live,g'⟩
   split at chk
   · rename_i m hm
     simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at chk
     have z : ∃ w, ordinaryStep s i = some w ∧ Live a w := by
       have ne : i ≠ .base .ECALL := by rintro rfl; cases hm
       cases live with
       | done d => rw [d.1] at f; cases f; exact (ne rfl).elim
       | ord y e _ q => rw [y] at f; cases f; exact ⟨_,e,q⟩
       | hash y _ _ _ => rw [y] at f; cases f; exact (ne rfl).elim
     obtain ⟨w,e,q⟩ := z
     have ex := (classify_sound hm s).symm.trans e

     have cost := chk.1.1
     have pos := chk.1.2
     rcases chk.2.elim (fun z => z.elim (fun z => z.elim (fun z => z.elim (fun z => z.elim
       (fun a => h.go a ex) (fun a => h.alt a ex)) (fun a => h.more a ex))
       (fun a => h.extra a ex)) (fun a => h.fold a ex)) (fun a => a.elim (fun z => h.roundStep z ex) (fun z => h.special z ex)) with ⟨c,z⟩|⟨nc,n,v,en,ex,z⟩
     · simp only [c,if_true] at cost
       exact .inl ⟨w,t,1,0,_,0,r.cap,.go f e,.skip,le_rfl,by decide,by decide,le_rfl,
         by omega,q,z⟩
     · simp only [nc,Bool.false_eq_true,if_false] at cost
       exact .inl ⟨w,v,1,1,_,_,r.cap,.go f e,.go g ((classify_sound en t).trans ex),
         le_rfl,le_rfl,by decide,pos,by omega,q,z⟩
   · simp only [Bool.and_eq_true,decide_eq_true_eq] at chk
     rw [isEcall_eq chk.1.1.1] at f
     rw [isEcall_eq chk.1.1.2] at g
     exact serviceStep h live f g (chk.2.trans bk) chk.1.2
 · cases chk

local notation "Run" => OracleComp HashSpec Execution
def SameBud (h : Hash) (k : Nat) (x y : Run) : Prop :=
 let a := evalWithAnswerFn h x
 let b := evalWithAnswerFn h y
 asked h y = asked h x ∧ b.exit = a.exit ∧ b.state.mem = a.state.mem ∧
 b.compressions = a.compressions ∧ b.cycles ≤ a.cycles + k
theorem chargeBud {h : Hash} {x y : Run} {c d j k : Nat} (bl : Nat)
 (p : SameBud h j x y) (le : j+d ≤ k+c) :
 SameBud h k ((fun r => r.charge c bl) <$> x) ((fun r => r.charge d bl) <$> y) := by
 obtain ⟨q,e,m,k,l⟩ := p
 simp only [SameBud,map_eq_bind_pure_comp,asked_bind,Function.comp_apply,asked_pure,
  List.append_nil,evalWithAnswerFn_bind,evalWithAnswerFn_pure,Execution.charge]
 exact ⟨q,e,m,congrArg (bl + ·) k,by omega⟩

theorem runSim {a b : Image} (w : Local a b)
 (h : Hash) (n m k : Nat) (s t : St) (r : Ready a k s t)
 (le : (evalWithAnswerFn h (execute a n s)).cycles + k < m)
 (done : (evalWithAnswerFn h (execute a n s)).exit ≠ .unfinished) :
 SameBud h k (execute a n s) (execute b m t) := by
 induction fuel : n+m using Nat.strong_induction_on generalizing n m k s t with
 | h fuel ih =>
   cases n with
   | zero => exact (done rfl).elim
   | succ n =>
    cases m with
    | zero => omega
    | succ m =>
     rcases w k s t r with ⟨u,v,l,p,c,d,j,f,g,hl,hp,lt,dp,z,e⟩ | ⟨f,o,hlt|qry⟩
     · rw [show n+1=n+1-l+l by omega,f.execute] at done le ⊢
       rw [show m+1=m+1-p+p by omega,g.execute]
       simp only [map_eq_bind_pure_comp,evalWithAnswerFn_bind,Function.comp_apply,
         evalWithAnswerFn_pure,Execution.charge] at done le
       exact chargeBud 0 (ih (n+1-l+(m+1-p)) (by omega) _ _ _ _ _ e (by omega) done rfl) z
     · obtain ⟨x,y,z,p⟩ := hlt
       simp [SameBud,execute,f,o,x,y,z,p]
     · obtain ⟨x,y,u,v,q,g⟩ := qry
       rw [execute_hash n f x u] at done le ⊢
       rw [execute_hash m o y v,q]
       simp only [evalWithAnswerFn_bind,map_eq_bind_pure_comp,Function.comp_apply,
         evalWithAnswerFn_pure,Execution.charge] at done le
       change ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks +
         (evalWithAnswerFn h (execute a n (writeHash s (h (hashInput s))))).cycles + k < m+1 at le
       have pos : 0 < ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks :=
         Nat.mul_pos (by decide) (Nat.succ_pos _)
       have next := ih (n+m) (by omega) n m k _ _ (g (h (hashInput s))) (by omega) done rfl
       have ch := chargeBud (c:=ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks)
         (k:=k) (d:=ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks)
         (hashInput s).blocks next le_rfl
       simp only [SameBud,asked_bind,evalWithAnswerFn_bind]
       exact ⟨congrArg (_ ++ ·) ch.1,ch.2⟩
set_option maxRecDepth 8192
def compactVerifyCode := listed physical 1432 0
def compactVerifyImage : Image := ⟨compactVerifyCode,verifyImage.data⟩
theorem logicalWords : verifyImage.code = (List.range 1560).map (wordAt logical) := by
 exact (matched (rom:=logical) (xs:=verifyImage.code) (i:=0) (n:=1560) (by decide +kernel)).trans (listedZero _ _)
theorem old : On logical 1560 verifyImage := onCode logicalWords (by decide)
theorem checked : Local verifyImage compactVerifyImage :=
 step_preserves old (onCode (a:=compactVerifyImage) (listedZero physical 1432) (by decide)) everyRow
def images (a : Image) : Program → Image
 | .verify => a
 | p => SgReloc.compactImages p
abbrev sub (a : Image) := Top.sub69 layout69 (images a)
def compactImages := images compactVerifyImage
def compactSubmission := sub compactVerifyImage
abbrev Inp := Input Red.Sizes69 .verify
def Init (a : Image) (i : Inp) := initialState (sub a) .verify i
theorem enter {s : St} (h : s.pc = 0x1000) : Rel 1367 s s := by
 refine ⟨0,by decide,by decide,h,h,rfl,fun _ _ => rfl,?_,(fun _ hz => by cases hz),(fun _ hz => by cases hz),(fun _ hz => by cases hz),fun _ hz => by cases hz⟩
 intro z hz
 change z ∈ ([] : List Fact) at hz
 cases hz
theorem enterInit (a b : Image) (i : Input Red.Sizes69 .verify) (e : a.data = b.data) :
 Rel 1367 (Init a i) (Init b i) := by
 have same : Init a i = Init b i := by
   rcases a with ⟨ac,ad⟩
   rcases b with ⟨bc,bd⟩
   change ad = bd at e
   subst bd
   rfl
 rw [← same]
 apply enter
 rcases i with ⟨msg,pk,sig⟩
 change (initialState (sub a) .verify (msg,pk,sig)).pc = _
 simp only [initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
   ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.pc_writeBytesAsWords]
 rfl

theorem bound (h : Hash) (i : Inp) :
 (evalWithAnswerFn h (execute verifyImage CYCLE_LIMIT (Init verifyImage i))).cycles ≤ 549233 := by
 rcases i with ⟨msg,pk,sig⟩
 have z := ((verify_sim_of_bgs bgsVerify_spec htVerify_spec paths_valid msg pk sig).eval h).2.2
 have w := PairedVerify.compBlocks_verifyIdeal_le h pk msg sig
 exact z.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _).trans (by decide))
theorem liftRun (h : Hash) (i : Inp)
 (live : Live verifyImage (Init verifyImage i))
 (le : (evalWithAnswerFn h (execute verifyImage CYCLE_LIMIT (Init verifyImage i))).cycles ≤ 549233)
 (done : (evalWithAnswerFn h (execute verifyImage CYCLE_LIMIT (Init verifyImage i))).exit ≠ .unfinished) :
 SameBud h 1367 (execute verifyImage CYCLE_LIMIT (Init verifyImage i))
   (execute compactVerifyImage CYCLE_LIMIT (Init compactVerifyImage i)) :=
 runSim checked h _ _ _ _ _ ⟨live,enterInit _ _ _ rfl⟩
   (lt_of_le_of_lt (Nat.add_le_add_right le _) (by decide)) done
theorem sim (h : Hash) (i : Inp) :
 SameBud h 1367 (execute verifyImage CYCLE_LIMIT (Init verifyImage i))
   (execute compactVerifyImage CYCLE_LIMIT (Init compactVerifyImage i)) := by
 rcases i with ⟨msg,pk,sig⟩
 refine liftRun h _ ?_ (bound h _) ?_
 · exact SimRun.toSixTrace (VerifyTopP.all_run_of_bgs (pk:=pk) bgsVerify_spec htVerify_spec paths_valid msg sig)
     (fun _ _ _ t _ => .done ⟨t.1.1,t.1.2.1⟩)
 · have e := ((verify_sim_of_bgs bgsVerify_spec htVerify_spec paths_valid msg pk sig).eval h).1
   exact fun bad => by
     have eq := e.symm.trans bad
     split at eq <;> cases eq
theorem transport (a b : Image) (ok : PairedVerifierOk (images a))
 (lim : ∀ h i, (evalWithAnswerFn h (execute a CYCLE_LIMIT (Init a i))).cycles ≤ 549233)
 (rel : ∀ h i, SameBud h 1367 (execute a CYCLE_LIMIT (Init a i)) (execute b CYCLE_LIMIT (Init b i))) :
 PairedVerifierOk (images b) ∧ (sub b).VerificationCycles 550600 := by
 suffices ∀ h i, (evalWithAnswerFn h ((sub b).run .verify i)).cycles ≤
     550600 from by
  refine ⟨?_,this⟩
  intro h i
  obtain ⟨o,k,l,c⟩ := ok h i
  obtain ⟨q,e,_,bl,_⟩ := rel h i
  refine ⟨Eq.trans ?_ o,Eq.trans ?_ k,Eq.trans ?_ l,lt_of_le_of_lt (this h i) (by decide)⟩
  · simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,readOutput]
    exact congrArg (fun x : Exit => if x = .success then some () else none) e
  · simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact bl
  · rw [callsLength,callsLength]
    simp only [Submission.run,asked_bind,asked_pure,List.append_nil]
    exact congrArg List.length q
 intro h i
 simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
 exact (rel h i).2.2.2.2.trans ((Nat.add_le_add_right (lim h i) _).trans (by decide))
theorem result : PairedVerifierOk compactImages ∧ compactSubmission.VerificationCycles 550600 :=
 transport verifyImage compactVerifyImage (verify_ok rfl) bound sim
theorem compact_verify_ok : PairedVerifierOk compactImages := result.1
theorem compact_verify_cycles : compactSubmission.VerificationCycles 550600 := result.2
theorem size : compactVerifyImage.byteSize = 6673 := by
 change 4 * compactVerifyCode.length + verifyDisk.length = _
 rw [compactVerifyCode,listedZero,List.length_map,List.length_range,verifyDisk_length]
theorem compact_admission : compactSubmission.Admission := by
 have h := SgReloc.compact_admission
 refine ⟨h.1,?_⟩
 intro p
 cases p with
 | keygen => exact h.2 .keygen
 | sign => exact h.2 .sign
 | verify => exact ⟨size.trans_lt (by decide),(h.2 .verify).2⟩
theorem add {k s v : Nat} (x : k=2556) (y : s=15450) (z : v=6673) : k+s+v=24679 :=
 congrArg₂ Nat.add (congrArg₂ Nat.add x y) z
theorem algorithm_bytes :
 (compactImages .keygen).byteSize + (compactImages .sign).byteSize +
 (compactImages .verify).byteSize = 24679 :=
  add (S54Kg.keygen_byteSize' SgReloc.compactSignImage) SgReloc.compact_size size
end ShrincsGolfCandidate.S2769.Machine.Survive.VfReloc
