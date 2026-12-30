import ShrincsGolfCandidate.Match.Machine.SgRelocRows
import ShrincsGolfCandidate.Match.Machine.SgRelocChecks1
import ShrincsGolfCandidate.Match.Machine.SgRelocChecks2
import ShrincsGolfCandidate.Match.Machine.SgRelocChecks3
import ShrincsGolfCandidate.Match.Machine.SignAll

section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
theorem b0 : batch 0 250 = true := by decide +kernel
theorem b250 : batch 250 250 = true := by decide +kernel
theorem b500 : batch 500 250 = true := by decide +kernel
theorem b750 : batch 750 250 = true := by decide +kernel
theorem b1000 : batch 1000 250 = true := by decide +kernel
theorem b1250 : batch 1250 250 = true := by decide +kernel
theorem b1500 : batch 1500 250 = true := by decide +kernel
theorem b1750 : batch 1750 250 = true := by decide +kernel
end ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
end

namespace ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
set_option maxRecDepth 512
set_option maxHeartbeats 3000000
set_option Elab.async false
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
local notation "St" => MachineState
def Halt (a : Image) (s : St) := fetch a s = some (.base .ECALL) ∧ s.getReg .x5 = 1#64
def Live (a : Image) (s : St) := SixTrace a s (Halt a)
inductive Reach (a : Image) (start : St → Prop) : St → Prop where
 | init {s} : start s → Reach a start s
 | ord {s i t} : Reach a start s → fetch a s = some i → ordinaryStep s i = some t → Reach a start t
 | hash {s} : Reach a start s → fetch a s = some (.base .ECALL) → s.getReg .x5 = 0 →
    hashArgumentsValid s = true → ∀ v, Reach a start (writeHash s v)
def SixAt (s : St) : Prop :=
 (s.pc = 0x196c → s.getMem (s.getReg .x2 + 136) = 0x1f6c) ∧
 (s.pc = 0x1b1c → s.getMem (s.getReg .x2) ∈ [0x18f8,0x195c]) ∧
 (s.pc = 0x1e78 → s.getMem (s.getReg .x2) ∈ [0x18f8,0x1af4]) ∧
 (s.pc = 0x23dc → s.getMem (s.getReg .x2 + 120) = 0x38bc) ∧
 (s.pc = 0x4d1c → s.getMem (s.getReg .x2 - 8) = 0x1984) ∧
 (s.pc = 0x47f4 → s.getReg .x1 = 0x47cc → s.getMem (s.getReg .x4 + 64) ∈ [0,1,2,3])
def SixRom (a : Image) : Prop :=
 (∀ s : St, s.pc = 0x196c → fetch a s = some (.base (.LD .x1 .x2 136#12))) ∧
 (∀ s : St, s.pc = 0x1b1c → fetch a s = some (.base (.LD .x1 .x2 0#12))) ∧
 (∀ s : St, s.pc = 0x1e78 → fetch a s = some (.base (.LD .x1 .x2 0#12))) ∧
 (∀ s : St, s.pc = 0x23dc → fetch a s = some (.base (.LD .x1 .x2 120#12))) ∧
 (∀ s : St, s.pc = 0x4d1c → fetch a s = some (.base (.LD .x1 .x2 4088#12))) ∧
 (∀ s : St, s.pc = 0x47f4 → fetch a s = some (.base (.LD .x5 .x4 64#12)))
theorem here {a : Image} {s : St} (h : Live a s) (i : Instruction)
    (f : fetch a s = some i) : SixOK i s := by
 cases h with
 | done d => rw [d.1] at f; cases f; exact True.intro
 | ord g _ v _ => rw [g] at f; cases f; exact v
 | hash g _ _ _ => rw [g] at f; cases f; exact True.intro
theorem liveReach {a : Image} {start : St → Prop}
    (z : ∀ s, start s → Live a s) {u} (r : Reach a start u) : Live a u := by
 induction r with
 | init h => exact z _ h
 | ord _ f o ih =>
   cases ih with
   | done d => rw [d.1] at f; cases f; exact absurd rfl (ordinaryStep_ne_ecall o)
   | ord g b _ t => rw [g] at f; cases f; rw [b] at o; cases o; exact t
   | hash g _ _ _ => rw [g] at f; cases f; exact absurd rfl (ordinaryStep_ne_ecall o)
 | hash _ f x _ v ih =>
   cases ih with
   | done d => rw [d.2] at x; contradiction
   | ord g b _ _ => rw [f] at g; cases g; exact absurd rfl (ordinaryStep_ne_ecall b)
   | hash _ _ _ t => exact t v
theorem sixAt_of_trace {a : Image} {start : St → Prop} (rom : SixRom a)
    (z : ∀ s, start s → Live a s) {s} (r : Reach a start s) : SixAt s := by
 have h := here (liveReach z r)
 obtain ⟨a1,a2,a3,a4,a5,a6⟩ := rom
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro e
   have g := h _ (a1 _ e)
   unfold SixOK at g
   rw [e] at g
   exact g
 · intro e
   have g := h _ (a2 _ e)
   unfold SixOK at g
   rw [e] at g
   simp only [List.mem_cons,List.not_mem_nil,or_false]
   exact g
 · intro e
   have g := h _ (a3 _ e)
   unfold SixOK at g
   rw [e] at g
   simp only [List.mem_cons,List.not_mem_nil,or_false]
   exact g
 · intro e
   have g := h _ (a4 _ e)
   unfold SixOK at g
   rw [e] at g
   exact g
 · intro e
   have g := h _ (a5 _ e)
   unfold SixOK at g
   rw [e] at g
   exact g
 · intro e
   have g := h _ (a6 _ e)
   unfold SixOK at g
   rw [e] at g
   exact g
theorem everyRow (j : Nat) (h : j < 7841) : checkRow (recordAt j) = true := by
 simpa only [Nat.zero_add] using bat 0 7841 j h (batchJoin 0 250 7591 b0 (batchJoin 250 250 7341 b250 (batchJoin 500 250 7091 b500 (batchJoin 750 250 6841 b750 (batchJoin 1000 250 6591 b1000 (batchJoin 1250 250 6341 b1250 (batchJoin 1500 250 6091 b1500 (batchJoin 1750 250 5841 b1750 (batchJoin 2000 250 5591 b2000 (batchJoin 2250 250 5341 b2250 (batchJoin 2500 250 5091 b2500 (batchJoin 2750 250 4841 b2750 (batchJoin 3000 250 4591 b3000 (batchJoin 3250 250 4341 b3250 (batchJoin 3500 250 4091 b3500 (batchJoin 3750 250 3841 b3750 (batchJoin 4000 250 3591 b4000 (batchJoin 4250 250 3341 b4250 (batchJoin 4500 250 3091 b4500 (batchJoin 4750 250 2841 b4750 (batchJoin 5000 250 2591 b5000 (batchJoin 5250 250 2341 b5250 (batchJoin 5500 250 2091 b5500 (batchJoin 5750 250 1841 b5750 (batchJoin 6000 250 1591 b6000 (batchJoin 6250 250 1341 b6250 (batchJoin 6500 250 1091 b6500 (batchJoin 6750 250 841 b6750 (batchJoin 7000 250 591 b7000 (batchJoin 7250 250 341 b7250 (batchJoin 7500 250 91 b7500 b7750)))))))))))))))))))))))))))))))
structure Holds (r : Row) (s t : St) : Prop where
 p : s.pc = r.p
 q : t.pc = r.tgt
 ram : s.mem = t.mem
 eq : ∀ a, r.eq a = true → s.getReg a = t.getReg a
 fs : ∀ z ∈ r.fs, (s.getReg z.1,t.getReg z.1) = z.2
 cs : ∀ z ∈ r.cs, t.getReg z.1 = z.2
 ds : ∀ z ∈ r.ds, s.getReg z.1 = t.getReg z.2.1 + z.2.2
 xs : ∀ a b, linked r.xs a b = true → s.getReg a = t.getReg b
def Rel (b : Nat) (s t : St) := ∃ j, j < 7841 ∧ (recordAt j).bud ≤ b ∧ Holds (recordAt j) s t
variable {s t : St} {r : Row}
theorem Holds.val (h : Holds r s t) {a x} (e : r.val a = some x) :
    (s.getReg a,t.getReg a) = x := by
 unfold Row.val at e
 split at e
 · rename_i ha; subst a; cases e; rfl
 split at e
 · rename_i k
   simp only [Bool.and_eq_true,decide_eq_true_eq] at k
   cases e
   rw [h.eq _ k.1,show t.getReg a = 16728064 from h.cs _ k.2]
   rfl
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
theorem Holds.act (h : Holds r s t) {j p q d e g eq v shift stamp} {u w : St}
 (ok : r.act j p q d e g eq v shift stamp = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x)
 (sh : ∀ x, d ≠ .x0 → shift = some x → u.getReg d = w.getReg g + x)
 (sw : ∀ x, stamp = some x → w.getReg e = x) : Rel r.cap u w := by
 simp only [Row.act,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨hj,cap⟩,hp⟩,hq⟩,hm⟩,he⟩,hw⟩,cc⟩,hh⟩ := ok
 let bb := recordAt j
 have keep {x} (hx : has bb.key x = true) {k} (hk : (!has r.key k) = true)
    (e : bb.key = r.key) : k ≠ x := by
   rw [e] at hx
   rintro rfl
   simp [hx] at hk
 have cx : ∀ a b, linked bb.xs a b = true → u.getReg a = w.getReg b := by
   intro i k hz
   rcases carry_ok cc hz with ⟨rfl,rfl,h1,h2⟩|⟨h1,h2,h3⟩
   · exact same h2 h1
   · rw [l _ h1,h.xs _ _ h3]
     rcases h2 with h0|hn
     · by_cases hb : k = .x0
       · rw [hb];rfl
       rw [n _ (h0 ▸ Ne.symm hb : e ≠ k)]
     · rw [n _ hn]
 have other : (∀ z ∈ bb.fs, (u.getReg z.1,w.getReg z.1) = z.2) ∧
   (∀ z ∈ bb.cs, w.getReg z.1 = z.2) ∧
   (∀ z ∈ bb.ds, u.getReg z.1 = w.getReg z.2.1 + z.2.2) ∧
   (∀ a b, linked bb.xs a b = true → u.getReg a = w.getReg b) := by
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
    · exact cx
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
        rcases of_decide_eq_true x with ⟨hd,hg,hv⟩|hs
        · rw [← hg]
          exact congrArg Prod.snd (put _ hd hv)
        · exact sw _ hs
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
    · exact cx
 refine ⟨j,hj,cap,a.trans hp.symm,b.trans hq.symm,c,?_,other.1,other.2.1,other.2.2.1,other.2.2.2⟩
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
theorem Holds.eff (h : Holds r s t) {j p q d e g eq v shift} {u w : St}
 (ok : r.eff j p q d e g eq v shift = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x)
 (sh : ∀ x, d ≠ .x0 → shift = some x → u.getReg d = w.getReg g + x) : Rel r.cap u w :=
 h.act (stamp:=none) ok a b c l n same put sh (by simp)
theorem Holds.effect (h : Holds r s t) {j p q d e g eq v} {u w : St}
 (ok : r.effect j p q d e g eq v = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem)
 (l : ∀ k, d ≠ k → u.getReg k = s.getReg k)
 (n : ∀ k, e ≠ k → w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg g)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg g) = x) : Rel r.cap u w := by
 exact h.eff (shift:=none) ok a b c l n same put (by simp)
theorem Holds.post (h : Holds r s t) {j p q d eq v} {u w : St}
 (ok : r.post j p q d eq v = true) (a : u.pc = p) (b : w.pc = q)
 (c : u.mem = w.mem)
 (keep : ∀ k, d ≠ k → u.getReg k = s.getReg k ∧ w.getReg k = t.getReg k)
 (same : d ≠ .x0 → eq = true → u.getReg d = w.getReg d)
 (put : ∀ x, d ≠ .x0 → v = some x → (u.getReg d,w.getReg d) = x) : Rel r.cap u w :=
 h.effect ok a b c (fun k y => (keep k y).1) (fun k y => (keep k y).2) same put
theorem Holds.write (h : Holds r s t) {j p q d eq v} {x y : Word}
 (ok : r.post j p q d eq v = true) (same : eq = true → x = y)
 (put : ∀ z, v = some z → (x,y) = z) :
 Rel r.cap ((s.setReg d x).setPC p) ((t.setReg d y).setPC q) := by
 apply h.post ok rfl rfl
 · cases d <;> exact h.ram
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
 (a : u.pc = p) (b : w.pc = q) (c : u.mem = w.mem)
 (f : u.regs = s.regs) (g : w.regs = t.regs) : Rel r.cap u w :=
 h.post ok a b c (fun k _ => by simp [MachineState.getReg,f,g])
   (fun e => (e rfl).elim) (fun _ e => (e rfl).elim)

theorem Holds.load (h : Holds r s t) (six : SixAt s) {k d a o}
 (ok : r.load k d a o = true) :
 let v := k.read s (s.getReg a + o)
 Rel r.cap ((s.setReg d v).setPC (r.p+4)) ((t.setReg d v).setPC (r.tgt+4)) := by
 simp only [Row.load] at ok
 split at ok
 · rename_i e; exact h.write e (fun _ => rfl) (by simp)
 simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨rfl,ok⟩ := ok
 have pick {j x} (e : r.next j d true (some (pair x)) = true)
      (b : s.getMem (s.getReg a + o) = x) :
      let v := s.getMem (s.getReg a + o)
      Rel r.cap ((s.setReg d v).setPC (r.p+4)) ((t.setReg d v).setPC (r.tgt+4)) := by
   subst x
   exact h.write e (fun _ => rfl) (fun _ e => Option.some.inj e)
 obtain ⟨h1,h2,h3,h4,h5,h6⟩ := six
 split at ok
 · rename_i e
   simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,beq_iff_eq] at ok
   obtain ⟨⟨⟨⟨⟨⟨rfl,rfl⟩,x,hx,y⟩,a0⟩,a1⟩,a2⟩,a3⟩ := ok
   have z := h6 (h.p.trans e) ((congrArg Prod.fst (h.val hx)).trans y)
   simp only [List.mem_cons,List.not_mem_nil,or_false] at z
   rcases z with l|l|l|l
   · exact pick a0 l
   · exact pick a1 l
   · exact pick a2 l
   · exact pick a3 l
 · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
   obtain ⟨rfl,ok⟩ := ok
   split at ok
   · rename_i e
     simp only [Bool.and_eq_true,beq_iff_eq] at ok
     obtain ⟨rfl,g⟩ := ok
     exact pick g (h1 (h.p.trans e))
   split at ok
   · rename_i e
     simp only [Bool.and_eq_true,beq_iff_eq] at ok
     obtain ⟨⟨rfl,g⟩,b⟩ := ok
     have z := h2 (h.p.trans e)
     simp only [List.mem_cons,List.not_mem_nil,or_false] at z
     rcases z with l|l
     · exact pick g ((congrArg s.getMem (BitVec.add_zero _)).trans l)
     · exact pick b ((congrArg s.getMem (BitVec.add_zero _)).trans l)
   split at ok
   · rename_i e
     simp only [Bool.and_eq_true,beq_iff_eq] at ok
     obtain ⟨⟨rfl,g⟩,b⟩ := ok
     have z := h3 (h.p.trans e)
     simp only [List.mem_cons,List.not_mem_nil,or_false] at z
     rcases z with l|l
     · exact pick g ((congrArg s.getMem (BitVec.add_zero _)).trans l)
     · exact pick b ((congrArg s.getMem (BitVec.add_zero _)).trans l)
   split at ok
   · rename_i e
     simp only [Bool.and_eq_true,beq_iff_eq] at ok
     obtain ⟨rfl,g⟩ := ok
     exact pick g (h4 (h.p.trans e))
   · simp only [Bool.and_eq_true,beq_iff_eq] at ok
     obtain ⟨⟨e,rfl⟩,g⟩ := ok
     exact pick g (by rw [← BitVec.sub_eq_add_neg];exact h5 (h.p.trans e))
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

theorem Holds.cross (h : Holds r s t) {a b} (ok : r.cross a b = true) :
 s.getReg a = t.getReg b := by
 simp only [Row.cross,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
 rcases ok with (⟨rfl,e⟩|e)|e
 · exact h.eq _ e
 · exact h.xs _ _ e
 · have g : s.getReg a = t.getReg b + 0 := h.ds _ (linked_ds_mem e)
   simpa using g
theorem Holds.src (h : Holds r s t) {a b} (ok : r.src a b = true) :
 a.eval s = b.eval t := by
 cases a <;> cases b <;> simp only [Row.src,beq_iff_eq,Src.eval] at ok ⊢ <;>
   first | contradiction | exact h.cross ok | exact ok
theorem Holds.copy (h : Holds r s t) {d e} (ok : r.copy d e = true) (x : Word) :
 Rel r.cap ((s.setReg d x).setPC (r.p+4)) ((t.setReg e x).setPC (r.tgt+4)) := by
 simp only [Row.copy,Bool.and_eq_true,decide_eq_true_eq] at ok
 apply h.effect ok.2 rfl rfl
 · have mem (s : St) (k : Reg) : (s.setReg k x).mem = s.mem := by cases k <;> rfl
   simp only [MachineState.setPC,mem,h.ram]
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
   · cases d <;> exact h.ram
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intros; rfl
   · intro ne y
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne];exact same y
   · intro z ne y
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne];exact put z y
 simp only [Row.drop] at ok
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
theorem Holds.go (h : Holds r s t) (six : SixAt s) {m u v}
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
     exact .inl ⟨e,h.frame a rfl h.q h.ram rfl rfl⟩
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
     · exact h.frame g rfl rfl h.ram rfl rfl
     · exact h.frame l rfl rfl h.ram rfl rfl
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
     refine .inr ⟨c,_,_,rfl,?_,h.load six g⟩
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
       h.frame g rfl rfl ?_ ?_ ?_⟩
     · simp only [Micro.exec,h.q,← h.eq _ ha,← h.eq _ hb,valid,if_true]
     · cases k <;> simp [StoreKind.write,MachineState.setWord32,MachineState.setHalfword,
         MachineState.setByte,MachineState.setMem,MachineState.setPC,MachineState.getMem,h.ram]
     · cases k <;> rfl
     · cases k <;> rfl
   · contradiction

theorem Holds.addr (h : Holds r s t) {a x o u} (ha : r.addr a x o u = true) :
 s.getReg a + o = t.getReg x + u := by
 simp only [Row.addr,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ha
 rcases ha with ⟨rfl,hx⟩|hz
 · rw [h.cross hx]
 · have q : s.getReg a = t.getReg x + (u-o) := h.ds _ (linked_ds_mem hz)
   rw [q,BitVec.add_assoc,BitVec.sub_add_cancel]
theorem Holds.alt (h : Holds r s t) (six : SixAt s) {m u v}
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
   · exact h.frame g rfl rfl h.ram rfl rfl
   · exact h.frame l rfl rfl h.ram rfl rfl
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
       h.frame g rfl rfl ?_ ?_ ?_⟩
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
theorem Holds.more (h : Holds r s t) (six : SixAt s) {m u v}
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
       · cases d <;> exact h.ram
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
     exact h.frame g rfl h.q h.ram rfl rfl
   · rename_i d op a b
     simp only [Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
     obtain ⟨z,hz,hc,g⟩ := ok
     simp only [Micro.exec,h.p,Option.some.injEq] at ex
     subst u
     apply h.effect g rfl h.q
     · cases d <;> exact h.ram
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · intro ne _
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,h.known hz]
       exact (h.cs _ hc).symm
     · intro x ne hx
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,h.known hz,h.cs _ hc]
       exact Option.some.inj hx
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
     simp only [MachineState.setPC,mem,h.ram]
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp only [MachineState.getReg_setPC,MachineState.getReg_setReg_eq hd,
       MachineState.getReg_setReg_eq he,implies_true]
   · intro w _ hw
     rw [MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setReg_eq hd,
       MachineState.getReg_setReg_eq he]
     exact Option.some.inj hw
 · contradiction
theorem Holds.fold (h : Holds r s t) (six : SixAt s) {m u v}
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
     · cases d <;> exact h.ram
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · simp
     · simp
     · intro z ne hz
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,e,Option.some.inj hz]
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
     exact h.frame g rfl h.q h.ram rfl rfl
   · rename_i d a o
     simp only [Bool.or_eq_true,Bool.and_eq_true,Option.any_eq_true] at ok
     simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq] at ex
     subst u
     rcases ok with ((⟨⟨hk,hx⟩,g⟩|⟨hx,g⟩)|⟨hx,g⟩)|⟨z,hz,g⟩
     · obtain ⟨h1,h2⟩ := of_decide_eq_true hk
       apply step g
       rw [h.cross hx,show t.getReg .x1 = 16727184 from h.cs _ h1,
          show t.getReg .x10 = 16728064 from h.cs _ h2,
          BitVec.sub_eq_add_neg,BitVec.add_comm o,← BitVec.add_assoc]
       rfl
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
theorem invCmp_ok (op : CmpOp) (x y : Word) :
 (invCmp op).eval x y = !(op.eval x y) := by
 cases op <;> simp [invCmp,CmpOp.eval,bne]
theorem Holds.extra (h : Holds r s t) (six : SixAt s) {m u v}
 (ok : r.extra m v = true) (ex : m.exec s = some u) :
 (r.cut = true ∧ Rel r.cap u t) ∨
 (r.cut = false ∧ ∃ n w, v = some n ∧ n.exec t = some w ∧ Rel r.cap u w) := by
 rw [Row.extra.eq_def] at ok
 split at ok
 · rename_i c
   refine .inl ⟨c,?_⟩
   split at ok
   · rename_i d x y
     simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
     subst u
     apply h.eff ok rfl h.q
     · cases d <;> exact h.ram
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · simp
     · simp
     · intro z ne hz
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne,← Option.some.inj hz]
       exact (BitVec.zero_add _).symm
   · rename_i d a y
     simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
     obtain ⟨rfl,z,hz,g⟩ := ok
     rw [← h.val hz] at g
     simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
     subst u
     apply h.effect g rfl h.q
     · cases a <;> exact h.ram
     · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
     · intros; rfl
     · simp
     · intro x ne hx
       rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ne]
       exact Option.some.inj hx
   · contradiction
 rename_i c
 have nc : r.cut = false := by simpa using c
 split at ok
 · rename_i d a b e x y
   simp only [Row.plus,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
   simp only [Micro.exec,Src.eval,BinOp.eval,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval]
   rcases ok with ⟨⟨ha,hb⟩,g⟩|⟨⟨⟨ha,hb⟩,ne⟩,g⟩
   · rw [h.cross ha,h.cross hb,BitVec.add_comm (t.getReg y)]
     exact h.copy g _
   · apply h.eff g rfl rfl
     · have mem (s : St) (k : Reg) (v : Word) : (s.setReg k v).mem = s.mem := by cases k <;> rfl
       simp only [MachineState.setPC,mem,h.ram]
     · intro k hn; exact MachineState.getReg_setReg_ne _ _ _ _ hn
     · intro k hn; exact MachineState.getReg_setReg_ne _ _ _ _ hn
     · simp
     · simp
     · intro z hd hz
       have v : s.getReg b = t.getReg y + (-736) := h.ds _ (linked_ds_mem hb)
       rw [MachineState.getReg_setPC,MachineState.getReg_setPC,
         MachineState.getReg_setReg_eq hd,MachineState.getReg_setReg_eq ne,
         h.cross ha,v,BitVec.add_assoc,Option.some.inj hz]
 · rename_i d a o e y
   simp only [Bool.and_eq_true] at ok
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   have eq : s.getReg a + o = 0#64 + (r.tgt+y) := h.addr ok.1
   rw [BitVec.zero_add] at eq
   simp only [h.q,Src.eval,BinOp.eval,eq]
   exact h.copy ok.2 _
 · rename_i d a o e x y
   rw [Bool.or_eq_true] at ok
   rcases ok with ok|ok
   · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
     obtain ⟨⟨rfl,rfl⟩,z,hz,g⟩ := ok
     rw [← h.val hz] at g
     simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
     subst u
     refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
     simp only [h.q,Src.eval,BinOp.eval]
     exact h.write g (by simp) (fun _ e => Option.some.inj e)
   simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
   obtain ⟨ne,z,_,ha,g⟩ := ok
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval]
   apply h.eff g rfl rfl
   · have mem (s : St) (k : Reg) (v : Word) : (s.setReg k v).mem = s.mem := by cases k <;> rfl
     simp only [MachineState.setPC,mem,h.ram]
   · intro k hn; exact MachineState.getReg_setReg_ne _ _ _ _ hn
   · intro k hn; exact MachineState.getReg_setReg_ne _ _ _ _ hn
   · simp
   · simp
   · intro v hn hv
     rw [MachineState.getReg_setPC,MachineState.getReg_setPC,MachineState.getReg_setReg_eq hn,
       MachineState.getReg_setReg_eq ne,← Option.some.inj hv,BitVec.add_assoc]
     exact h.addr ha
 · rename_i d x y e z w
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨rfl,g⟩ := ok
   simp only [Micro.exec,h.p,Src.eval,BinOp.eval,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,BinOp.eval]
   exact h.write g (by simp) (fun _ e => Option.some.inj e)
 · rename_i d a o e x u'
   simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
   obtain ⟨⟨ha,z,hz,hx,he⟩,g⟩ := ok
   have eq : s.getReg a = 0#64 + 1 := h.ds _ ha
   simp only [Micro.exec,h.p,Src.eval,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   simp only [h.q,Src.eval,eq,BitVec.zero_add,← hx,h.cs z hz,he]
   exact h.copy g _
 · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
   obtain ⟨rfl,z,hz,g⟩ := ok
   rw [← h.val hz] at g
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   exact h.write g (fun z => by rw [eq_of_beq z]) (fun _ z => Option.some.inj z)
 · simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at ok
   obtain ⟨⟨rfl,rfl⟩,z,hz,g⟩ := ok
   rw [← h.val hz] at g
   simp only [Micro.exec,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q]
   exact h.write g (fun z => by rw [eq_of_beq z]) (fun _ z => Option.some.inj z)
 · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨⟨⟨⟨rfl,ha⟩,hb⟩,l⟩,g⟩ := ok
   simp only [Micro.exec,h.cross ha,h.cross hb,h.p,Option.some.injEq] at ex
   subst u
   refine .inr ⟨nc,_,_,rfl,rfl,?_⟩
   rw [h.q,invCmp_ok]
   split <;> rename_i e
   · simp [e]; exact h.frame g rfl rfl h.ram rfl rfl
   · simp [e]; exact h.frame l rfl rfl h.ram rfl rfl
 · contradiction
theorem Holds.physOnly (h : Holds r s t) {v} (ok : r.physOnly v = true) :
 ∃ m w, v = some m ∧ m.exec t = some w ∧ Rel r.cap s w := by
 rw [Row.physOnly.eq_def] at ok
 split at ok
 · rename_i e o
   split at ok
   · subst e
     refine ⟨_,_,rfl,rfl,?_⟩
     rw [h.q]
     exact h.frame ok h.p rfl h.ram rfl rfl
   simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
   refine ⟨_,_,rfl,rfl,?_⟩
   rw [h.q]
   apply h.act ok.2 h.p rfl
   · cases e <;> exact h.ram
   · intros; rfl
   · intro k ne; exact MachineState.getReg_setReg_ne _ _ _ _ ne
   · simp
   · simp
   · simp
   · intro x hx
     rw [MachineState.getReg_setPC,MachineState.getReg_setReg_eq ok.1,Option.some.inj hx]
 · rename_i a o
   simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
   obtain ⟨z,hz,rfl,g⟩ := ok
   refine ⟨_,_,rfl,rfl,?_⟩
   rw [h.cs _ hz]
   exact h.frame g h.p rfl h.ram rfl rfl
 · contradiction
inductive Move (b : Image) : St → Nat → Nat → St → Prop where
 | skip {t : St} : Move b t 0 0 t
 | go {t v : St} {i} : fetch b t = some i → ordinaryStep t i = some v → Move b t 1 (instructionCycles i) v
theorem Move.execute {b t n c v} (h : Move b t n c v) (m : Nat) :
 execute b (m+n) t = (fun e => e.charge c 0) <$> execute b m v := by
 cases h with
 | skip => simp
 | go f g => exact execute_ordinary _ f g
def Ready (a : Image) (d : Nat) (s t : St) := Live a s ∧ Rel d s t
def Link (a b : Image) (d : Nat) (s t : St) :=
 (∃ u v k l x y e, Move a s k x u ∧ Move b t l y v ∧ k ≤ 1 ∧ l ≤ y ∧ l ≤ 1 ∧
    0 < k+l ∧ e + 14*y ≤ d + 15*x ∧ Ready a e u v) ∨
 (fetch a s = some (.base .ECALL) ∧ fetch b t = some (.base .ECALL) ∧
  ((s.getReg .x5 = 1 ∧ t.getReg .x5 = 1 ∧ t.getReg .x10 = s.getReg .x10 ∧ t.mem = s.mem) ∨
   (s.getReg .x5 = 0 ∧ t.getReg .x5 = 0 ∧ hashArgumentsValid s = true ∧
    hashArgumentsValid t = true ∧ hashInput t = hashInput s ∧
    ∀ ans, Ready a (d+130) (writeHash s ans) (writeHash t ans))))
def Local (a b : Image) := ∀ d s t, Ready a d s t → Link a b d s t
def On (rom n : Nat) (a : Image) :=
 ∀ (s : St) i, i < n → s.pc = BitVec.ofNat 64 (4096+4*i) →
    fetch a s = decodeInstruction (wordAt rom i)
theorem onCode {rom n : Nat} {a : Image} (h : a.code = (List.range n).map (wordAt rom)) (lim : n ≤ 4147) :
 On rom n a := by
 intro s i hi pc
 unfold fetch
 have b : 4096+4*i < 2^64 := by
   omega
 rw [pc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,if_pos (by omega),h,
   show (4096+4*i-4096)/4=i by omega]
 simp only [List.getElem?_map,List.getElem?_range hi,Option.map_some]
theorem serviceStep {a b : Image} (h : Holds r s t) (live : Live a s)
 (f : fetch a s = some (.base .ECALL)) (g : fetch b t = some (.base .ECALL))
 {d : Nat} (le : r.cap ≤ d+130) (c : r.service = true) : Link a b d s t := by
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
   · suffices v : Rel r.cap (writeHash s v) (writeHash t v) by
       obtain ⟨j,hj,k,l⟩ := v
       exact ⟨j,hj,k.trans le,l⟩
     apply h.frame go
     · exact congrArg (· + 4) h.p

     · exact congrArg (· + 4) h.q
     · simp only [writeHash,MachineState.writeWords,MachineState.setMem,MachineState.setPC,h.ram,z']
     · rfl
     · rfl
theorem step_preserves {a b : Image} (old : On logical 4147 a) (new : On physical 3557 b)
 (rom : SixRom a) (rows : ∀ j, j < 7841 → checkRow (recordAt j) = true) : Local a b := by
 rintro d s t ⟨live,j,hj,bd,h⟩
 have six := sixAt_of_trace (start:=Live a) rom (fun _ z => z) (.init live)
 have chk := rows j hj
 generalize recordAt j = r at h chk bd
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
     obtain ⟨m,v,en,ex,z⟩ := h.physOnly chk.2
     exact .inl ⟨s,v,0,1,0,_,r.cap,.skip,.go g ((classify_sound en t).trans ex),by decide,
       chk.1.2,le_rfl,by decide,by simpa using chk.1.1.trans bd,live,z⟩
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
     rcases chk.2.elim (fun w => w.elim (fun v => v.elim (fun z => z.elim (fun a => h.go six a ex) (fun a => h.alt six a ex)) (fun a => h.more six a ex)) (fun a => h.fold six a ex)) (fun a => h.extra six a ex) with ⟨yc,z⟩|⟨nc,n,v,en,ex,z⟩
     · have hle := chk.1.1
       rw [if_pos yc] at hle
       exact .inl ⟨w,t,1,0,_,0,r.cap,.go f e,.skip,le_rfl,le_rfl,by decide,by decide,
         hle.trans (Nat.add_le_add_right bd _),q,z⟩
     · have hle := chk.1.1
       rw [if_neg (by simp [nc])] at hle
       exact .inl ⟨w,v,1,1,_,_,r.cap,.go f e,.go g ((classify_sound en t).trans ex),le_rfl,
         chk.1.2,le_rfl,by decide,hle.trans (Nat.add_le_add_right bd _),q,z⟩
   · simp only [Bool.and_eq_true,decide_eq_true_eq] at chk
     rw [isEcall_eq chk.1.1.1] at f
     rw [isEcall_eq chk.1.1.2] at g
     exact serviceStep h live f g (chk.2.trans (Nat.add_le_add_right bd _)) chk.1.2
 · cases chk

local notation "Run" => OracleComp HashSpec Execution
def Same (h : Hash) (d : Nat) (x y : Run) : Prop :=
 let a := evalWithAnswerFn h x
 let b := evalWithAnswerFn h y
 asked h y = asked h x ∧ b.exit = a.exit ∧ b.state.mem = a.state.mem ∧
 b.compressions = a.compressions ∧ 14*b.cycles ≤ 15*a.cycles + d
theorem chargeSim {h : Hash} {x y : Run} {c d : Nat} (bl : Nat)
 {i j : Nat} (p : Same h j x y) (le : j+14*d ≤ i+15*c) :
 Same h i ((fun r => r.charge c bl) <$> x) ((fun r => r.charge d bl) <$> y) := by
 obtain ⟨q,e,m,k,l⟩ := p
 simp only [Same,map_eq_bind_pure_comp,asked_bind,Function.comp_apply,asked_pure,
  List.append_nil,evalWithAnswerFn_bind,evalWithAnswerFn_pure,Execution.charge]
 exact ⟨q,e,m,congrArg (bl + ·) k,by omega⟩
theorem runSim {a b : Image} (w : Local a b)
 (h : Hash) (n m d : Nat) (s t : St) (r : Ready a d s t)
 (le : 15*(evalWithAnswerFn h (execute a n s)).cycles + d < 14*m)
 (done : (evalWithAnswerFn h (execute a n s)).exit ≠ .unfinished) :
 Same h d (execute a n s) (execute b m t) := by
 induction fuel : n+m using Nat.strong_induction_on generalizing n m d s t with
 | h fuel ih =>
  cases n with
  | zero => exact (done rfl).elim
  | succ n =>
   cases m with
   | zero => omega
   | succ m =>
    rcases w d s t r with ⟨u,v,k,l,x,y,e,f,g,hk,hl,hl1,pos,cost,z⟩ | ⟨f,o,hlt|qry⟩
    · have lm : l ≤ m+1 := by omega
      rw [show n+1=n+1-k+k by omega,f.execute] at done le ⊢
      rw [show m+1=m+1-l+l by omega,g.execute]
      simp only [map_eq_bind_pure_comp,evalWithAnswerFn_bind,Function.comp_apply,
        evalWithAnswerFn_pure,Execution.charge] at done le
      apply chargeSim 0 _ cost
      exact ih (n+1-k+(m+1-l)) (by omega) (n+1-k) (m+1-l) e u v z (by omega) done rfl
    · obtain ⟨x,y,z,p⟩ := hlt
      simp [Same,execute,f,o,x,y,z,p]
      <;> omega
    · obtain ⟨x,y,u,v,q,g⟩ := qry
      rw [execute_hash n f x u] at done le ⊢
      rw [execute_hash m o y v,q]
      simp only [evalWithAnswerFn_bind,map_eq_bind_pure_comp,Function.comp_apply,
        evalWithAnswerFn_pure,Execution.charge] at done le
      have hc : 130 ≤ ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks := by
        unfold ORACLE_QUERY_RISCV_CYCLES Query.blocks
        omega
      change 15 * (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks + (evalWithAnswerFn h (execute a n (writeHash s (h (hashInput s))))).cycles) + d < 14*(m+1) at le
      have next := ih (n+m) (by omega) n m _ _ _ (g (h (hashInput s))) (by omega) done rfl
      have ch := chargeSim (i:=d) (c:=ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks)
        (d:=ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks next (by omega)
      simp only [Same,asked_bind,evalWithAnswerFn_bind]
      exact ⟨congrArg (_ ++ ·) ch.1,ch.2⟩
theorem callsLength {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
 calls h p = (asked h p).length := by
 induction p using OracleComp.inductionOn with
 | pure a => rfl
 | query_bind q k ih =>
   change 1 + calls h (k (h q)) = (asked h (k (h q))).length + 1
   rw [ih,Nat.add_comm]

abbrev sub (a : Image) := Top.sub69 layout69 (S54Kg.images69' a)
def Init (a : Image) (i : Input Red.Sizes69 .sign) := initialState (sub a) .sign i
def Certified (a b : Image) :=
 Local a b ∧ ∀ i, Ready a 255 (Init a i) (Init b i)
theorem reloc_transfer {a b : Image}
 (halt : ∀ h i, (evalWithAnswerFn h (execute a CYCLE_LIMIT (Init a i))).exit ≠ .unfinished)
 (bound : ∀ h i, (evalWithAnswerFn h ((sub a).run .sign i)).cycles ≤ 63943195366)
 (cert : Certified a b) (old : Signer.PairedSignerOk (S54Kg.images69' a)) :
 Signer.PairedSignerOk (S54Kg.images69' b) := by
 obtain ⟨w,start⟩ := cert
 intro h i
 have bound' := bound h i
 simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at bound'
 have lim : 15*(evalWithAnswerFn h (execute a CYCLE_LIMIT (Init a i))).cycles + 255 < 14*CYCLE_LIMIT :=
   lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 15 bound') 255) (by decide)
 have sim := runSim w h CYCLE_LIMIT CYCLE_LIMIT 255 _ _ (start i) lim (halt h i)
 let x := execute a CYCLE_LIMIT (Init a i)
 let y := execute b CYCLE_LIMIT (Init b i)
 have ex : (evalWithAnswerFn h y).exit = (evalWithAnswerFn h x).exit := sim.2.1
 have hm : ∀ p, (evalWithAnswerFn h y).state.getMem p =
     (evalWithAnswerFn h x).state.getMem p := congrFun sim.2.2.1

 have out : (evalWithAnswerFn h ((sub b).run .sign i)).output =
     (evalWithAnswerFn h ((sub a).run .sign i)).output := by
   simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
   change (if (evalWithAnswerFn h y).exit = .success then
     some (readBuffer (evalWithAnswerFn h y).state 80 S_BYTES) else none) =
     (if (evalWithAnswerFn h x).exit = .success then
     some (readBuffer (evalWithAnswerFn h x).state 80 S_BYTES) else none)
   simp only [ex,readBuffer,MachineState.getByte,hm]
 have q : calls h ((sub b).run .sign i) = calls h ((sub a).run .sign i) := by
   rw [callsLength,callsLength]
   simp only [Submission.run,asked_bind,asked_pure,List.append_nil]
   exact congrArg List.length sim.1
 obtain ⟨o,k,l,c⟩ := old h i
 refine ⟨out.trans o,?_,q.trans l,?_⟩
 · simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at k ⊢
   exact sim.2.2.2.1.trans k
 · simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at c ⊢
   suffices v : (evalWithAnswerFn h y).cycles < CYCLE_LIMIT from v
   have bnd := sim.2.2.2.2
   change 14*(evalWithAnswerFn h y).cycles ≤ 15*(evalWithAnswerFn h x).cycles + 255 at bnd
   change 15*(evalWithAnswerFn h x).cycles + 255 < 14*CYCLE_LIMIT at lim
   omega
def listed (rom : Nat) : Nat → Nat → List (BitVec 32)
 | 0,_ => []
 | n+1,i => wordAt rom i :: listed rom n (i+1)
theorem listedEq (rom n i : Nat) :
 listed rom n i = (List.range' i n).map (wordAt rom) := by
 induction n generalizing i with
 | zero => rfl
 | succ n ih => rw [listed, List.range'_succ,List.map_cons,ih]
theorem listedZero (rom n : Nat) :
 listed rom n 0 = (List.range n).map (wordAt rom) := by
 rw [listedEq,List.range_eq_range']
def matchesRom (rom : Nat) : List (BitVec 32) → Nat → Nat → Bool
 | [],n,_ => n == 0
 | _::_,0,_ => false
 | x::xs,n+1,i => if x == wordAt rom i then matchesRom rom xs n (i+1) else false
theorem matched {rom xs n i} (h : matchesRom rom xs n i = true) :
 xs = listed rom n i := by
 induction xs generalizing n i with
 | nil =>
   cases n with
   | zero => rfl
   | succ n => simp [matchesRom] at h
 | cons x xs ih =>
   cases n with
   | zero => contradiction
   | succ n =>
     simp [matchesRom] at h
     rw [listed,h.1,ih h.2]
set_option maxRecDepth 8000
def compactSignCode := listed physical 3557 0
def compactSignImage : Image := ⟨compactSignCode,signImage.data⟩
theorem logicalWords : signImage.code = (List.range 4147).map (wordAt logical) := by
 exact (matched (rom:=logical) (xs:=signImage.code) (i:=0) (n:=4147) (by decide +kernel)).trans (listedZero _ _)
theorem old : On logical 4147 signImage := onCode logicalWords (by decide)
theorem sixRom : SixRom signImage := by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro s e; exact (old s 603 (by decide) e).trans rfl
 · intro s e; exact (old s 711 (by decide) e).trans rfl
 · intro s e; exact (old s 926 (by decide) e).trans rfl
 · intro s e; exact (old s 1271 (by decide) e).trans rfl
 · intro s e; exact (old s 3911 (by decide) e).trans rfl
 · intro s e; exact (old s 3581 (by decide) e).trans rfl
theorem signLive (i : Input Red.Sizes69 .sign) : Live signImage (Init signImage i) :=
 (sign_ok i.1 i.2).2
theorem sign_sixAt : ∀ s, Reach signImage (fun s => ∃ i, s = Init signImage i) s → SixAt s := by
 intro s e
 exact sixAt_of_trace sixRom (by rintro _ ⟨i,rfl⟩;exact signLive i) e
theorem enter {s : St} (h : s.pc = 0x1000) : Rel 255 s s := by
 refine ⟨0,by decide,by decide,h,h,rfl,fun _ _ => rfl,?_,(fun _ hz => by cases hz),(fun _ hz => by cases hz),fun a b hz => by change (0 : Nat).testBit (ix a b) = true at hz; simp at hz⟩
 intro z hz
 change z ∈ ([] : List Fact) at hz
 cases hz
theorem enterInit (a b : Image) (i : Input Red.Sizes69 .sign) (e : a.data = b.data) :
 Rel 255 (Init a i) (Init b i) := by
 have same : Init a i = Init b i := by
   rcases a with ⟨ac,ad⟩
   rcases b with ⟨bc,bd⟩
   change ad = bd at e
   subst bd
   rfl
 rw [← same]
 apply enter
 rcases i with ⟨sk,msg⟩
 change (initialState (sub a) .sign (sk,msg)).pc = _
 simp only [initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
   ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.pc_writeBytesAsWords]
 rfl
theorem checked : Certified signImage compactSignImage := by
 refine ⟨step_preserves old (onCode (rom:=physical) (n:=3557) (a:=compactSignImage) (listedZero physical 3557) (by decide)) sixRom everyRow,fun i => ⟨signLive i,?_⟩⟩
 exact enterInit signImage compactSignImage i rfl
theorem compact_extent : compactSignImage.code.length = 3557 ∧ compactSignImage.data.length = 1222 :=
 ⟨show compactSignCode.length = 3557 by rw [compactSignCode,listedZero,List.length_map,List.length_range],BootPack.signDisk_len⟩
theorem compact_size : compactSignImage.byteSize = 15450 := by
 rw [Image.byteSize,compact_extent.1,compact_extent.2]
theorem replaceSign (a b : Image) (h : (sub a).Admission)
 (dataEq : a.data = b.data) (lim : b.byteSize < MAX_PROGRAM_BYTES) : (sub b).Admission := by
 refine ⟨h.1,?_⟩
 intro p
 cases p with
 | keygen => exact h.2 .keygen
 | verify => exact h.2 .verify
 | sign =>
   have t : LayoutValid layout69 Red.Sizes69 a := (h.2 .sign).2
   refine ⟨lim,?_⟩
   change LayoutValid layout69 Red.Sizes69 b
   simpa only [LayoutValid,dataBase,dataEq] using t
def compactImages := S54Kg.images69' compactSignImage
def compactSubmission := Top.sub69 layout69 compactImages
theorem compact_admission : compactSubmission.Admission :=
 replaceSign signImage compactSignImage admission69 rfl (compact_size.trans_lt (by decide))
theorem total (a b : Image) (n m : Nat)
 (x : (S54Kg.images69' a .keygen).byteSize = n)
 (y : b.byteSize = 15450)
 (z : (S54Kg.images69' a .verify).byteSize = m) :
 (S54Kg.images69' b .keygen).byteSize + (S54Kg.images69' b .sign).byteSize +
 (S54Kg.images69' b .verify).byteSize = n+15450+m :=
 congrArg₂ Nat.add (congrArg₂ Nat.add x y) z
theorem algorithm_bytes :
 (S54Kg.images69' compactSignImage .keygen).byteSize + (S54Kg.images69' compactSignImage .sign).byteSize +
 (S54Kg.images69' compactSignImage .verify).byteSize = 2556+15450+7185 :=
 total signImage compactSignImage 2556 7185 keygen_byteSize compact_size verify_byteSize'
theorem compact_ok :
    Signer.PairedSignerOk (S54Kg.images69' compactSignImage) := by
  refine reloc_transfer ?_ sign_cycles checked sign_all
  intro h i
  have e := (sign_halt h i).2
  exact fun bad => by
    have eq := e.symm.trans bad
    split at eq <;> cases eq

end ShrincsGolfCandidate.S2769.Machine.Survive.SgReloc
