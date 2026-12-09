import ShrincsGolfCandidate.S2795.Machine.FtsSignAll
import ShrincsGolfCandidate.S2795.Machine.FtsSignTree

/-! # `bgs_sign`: prologue, return, and the whole routine for any owner spec -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

shrincs_block bP := symRun {} ((CODE_bgs_sign.drop 0).take 14) 0x2464#64 40
shrincs_block bI := symRun {} ((CODE_bgs_sign.drop 57).take 9) 0x2548#64 40
shrincs_block bE := symRun {} ((CODE_bgs_sign.drop 105).take 8) 0x2608#64 40
shrincs_block bX := symRun {} ((CODE_restore.drop 3).take 12) 0x2634#64 40

/-! ### Saved registers -/

/-- Writes at number addresses, the last one first. -/
def chain (d : Word) (b : Word) : List (Nat × Word) → Word
  | [] => d
  | (a, v) :: l => if b = BitVec.ofNat 64 a then v else chain d b l

theorem chain_out {d b : Word} : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, b ≠ BitVec.ofNat 64 x.1) → chain d b l = d
  | [], _ => rfl
  | (a, v) :: l, h => by rw [chain, if_neg (h _ List.mem_cons_self)]; exact chain_out fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem chain_get {d : Word} {a : Nat} {v : Word} (ha : a < 2 ^ 64) : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, x.1 < 2 ^ 64 ∧ (x.1 = a → x.2 = v)) →
    (a, v) ∈ l → chain d (BitVec.ofNat 64 a) l = v
  | (a', v') :: l, h, hm => by
    have h0 := h _ List.mem_cons_self
    rw [chain]
    by_cases c : a' = a
    · rw [if_pos (by rw [c])]; exact h0.2 c
    · rw [if_neg]
      · refine chain_get ha (fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
        rcases List.mem_cons.1 hm with e | e
        · exact absurd (congrArg Prod.fst e).symm c
        · exact e
      · intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt h0.1] at this; exact c this.symm

theorem sub_imm (x : Word) (j : Nat) (hj : 0 < j) (h : j ≤ x.toNat) : x + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (x.toNat - j) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The frame at `q` and the registers it keeps. -/
def saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 72, s.getReg .x24), (q + 64, s.getReg .x23), (q + 56, s.getReg .x22), (q + 48, s.getReg .x21), (q + 40, s.getReg .x20), (q + 32, s.getReg .x19),
    (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]

theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackOK s 224) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = 0x249c#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x8, .x9, .x22] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 80 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (80 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have hb : bP.res.obligs s := by
    simp only [Result.obligs, bP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have v : ∀ j, 0 < j → j ≤ 80 → j % 8 = 0 → accessValid (s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j)) 8 = true := fun j h0 hj h8 => by
      rw [e j h0 hj]; exact valid8 (by omega) (by omega)
    exact ⟨v 8 (by decide) (by decide) rfl, v 16 (by decide) (by decide) rfl, v 24 (by decide) (by decide) rfl, v 32 (by decide) (by decide) rfl,
      v 40 (by decide) (by decide) rfl, v 48 (by decide) (by decide) rfl, v 56 (by decide) (by decide) rfl, v 64 (by decide) (by decide) rfl,
      v 72 (by decide) (by decide) rfl, v 80 (by decide) (by decide) rfl⟩
  have hm : ∀ b, (bP.res.toState s).getMem b = chain (s.getMem b) b (saves q s) := fun b => by
    simp only [saves, chain]
    rw [← e 8 (by decide) (by decide), ← e 16 (by decide) (by decide), ← e 24 (by decide) (by decide), ← e 32 (by decide) (by decide), ← e 40 (by decide) (by decide),
      ← e 48 (by decide) (by decide), ← e 56 (by decide) (by decide), ← e 64 (by decide) (by decide), ← e 72 (by decide) (by decide),
      show BitVec.ofNat 64 q = _ from (e 80 (by decide) (by decide)).symm]
    rfl
  refine ⟨_, symRun_sound bP (bsAt 0 14 (by decide)) s hpc hb, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact e 80 (by decide) (by decide)
  · rw [hm]
    have hb := hb _ List.mem_cons_self
    simp only [eq] at hb
    refine chain_out fun x hx c => ?_
    have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
  · rw [eq] at hx
    rw [hm]
    have hr : ∀ y ∈ saves q s, q ≤ y.1 ∧ y.1 < q + 80 := fun y hy => by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine chain_get (by have := hr x hx; omega) (fun y hy => ⟨by have := hr y hy; omega, fun c => ?_⟩) hx
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only at c; omega)

theorem runX (t : MachineState) (hpc : t.pc = 0x2608#64) (fb q : Nat) (a b : Node) (s : MachineState) (hfb : BufA fb) (hq : q + 80 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 80 ≤ MEMORY_BYTES) (h2 : t.getReg .x2 = BitVec.ofNat 64 q) (h23 : t.getReg .x23 = BitVec.ofNat 64 fb)
    (ha : NodeAt t (BitVec.ofNat 64 fb) a) (hb : NodeAt t (BitVec.ofNat 64 (fb + 32)) b)
    (hs : ∀ x ∈ saves q s, t.getMem (BitVec.ofNat 64 x.1) = x.2)
    (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s t) :
    ∃ v, Steps signImage t 20 20 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = t.getMem x) ∧
      NodeRegs v .x10 .x11 .x12 a ∧ NodeRegs v .x13 .x14 .x15 b := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o1 : bE.res.obligs t := by
    simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h23]
    rcases hfb with rfl | rfl <;> decide
  have s1 := symRun_sound bE (bsAt 105 8 (by decide)) t hpc o1
  have r1 : RegsPreserved callerClob t (bE.res.toState t) := SymState.regsPreserved rfl t _
  have m1 : ∀ a, (bE.res.toState t).getMem a = t.getMem a := fun a => rfl
  have p1 : (bE.res.toState t).pc = 0x2634#64 := rfl
  have a5 : (bE.res.toState t).getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) h2).trans (bv_ofNat_add q 80)
  have na : NodeRegs (bE.res.toState t) .x10 .x11 .x12 a := by
    rw [← h23] at ha; exact ha
  have nb : NodeRegs (bE.res.toState t) .x13 .x14 .x15 b := by
    obtain ⟨b0, b1, b2⟩ := hb
    rw [bv_ofNat_add _ 8] at b1; rw [bv_ofNat_add _ 16] at b2
    have e : ∀ j, t.getMem (t.getReg .x23 + BitVec.ofNat 64 j) = t.getMem (BitVec.ofNat 64 (fb + j)) := fun j => by rw [h23, bv_ofNat_add]
    exact ⟨(e 32).trans b0, (e 40).trans b1, (e 48).trans b2⟩
  generalize bE.res.toState t = u at *
  have u2 : u.getReg .x2 = BitVec.ofNat 64 q := (r1 _ (by decide)).trans h2
  have o2 : bX.res.obligs u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 72 → accessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact valid8 (by omega) (by omega)
    simp only [Result.obligs, bX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 0 rfl (by decide), v 8 rfl (by decide), v 16 rfl (by decide), v 24 rfl (by decide), v 32 rfl (by decide), v 40 rfl (by decide), v 48 rfl (by decide),
      v 56 rfl (by decide), v 64 rfl (by decide), v 72 rfl (by decide)⟩
  have s2 := symRun_sound bX (CodeAt.sub codeAt_SG_restore 3 12 (by decide)) u p1 o2
  have r2 : RegsPreserved (.x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]) u (bX.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ saves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add, m1]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2, m1]; exact hs (q, s.getReg .x1) (by simp [saves])
  refine ⟨_, s1.trans s2, ?_, fun r hr => ?_, fun x => m1 x, ?_, ?_⟩
  · change u.getMem (u.getReg .x2) &&& _ = _
    rw [ra]; rfl
  · by_cases c : r ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getReg .x5 = _
        rw [a5, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [saves])
      · exact ld 16 _ (by simp [saves])
      · exact ld 24 _ (by simp [saves])
      · exact ld 32 _ (by simp [saves])
      · exact ld 40 _ (by simp [saves])
      · exact ld 48 _ (by simp [saves])
      · exact ld 56 _ (by simp [saves])
      · exact ld 64 _ (by simp [saves])
      · exact ld 72 _ (by simp [saves])
    · rw [r2 r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), r1 r hr, hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: rdClob ++ [Reg.x24], x ∈ callerClob ∨ x ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] := by decide
      exact (key r h).elim hr c
  · exact na
  · exact nb

/-! ### The whole routine -/

theorem eEnd15 : eEnd 15 = 46 := by decide

theorem bgsSign_of {F : Nat} {B : Nat → Nat} (hO : OwnerSpec F B) (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (seed : BitVec 128) (gd : GoodDigest)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hsp : StackOK s 224) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    SimRun signImage s (ftsSignM seed gd) (rF F 15 + 6000) (fun t o c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1260), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.sh), (mnodeA 2, mnodeA 6), (0x4500, 0x4540),
        (0x5c200, 0x5c600), (0xa0000, 0xb0000), stk s 224] ∧
      NodeRegs t .x10 .x11 .x12 o.1.1 ∧ NodeRegs t .x13 .x14 .x15 o.1.2 ∧ NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1 ∧
      (∀ i < 46, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.1.getD i 0)) ∧
      (∀ k < gd.pos.uLog, NodeAt t (BitVec.ofNat 64 (mnodeA (if k < gd.pos.sh then k else 2 + (k - gd.pos.sh)))) (o.2.2.2.getD k 0)) ∧ Cost c (rK 15 + 6000) (rB B 15 + 128)) := by
  obtain ⟨e1, e2, e3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, e2, e3⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hU := uLog_mem gd.pos
  have h2 := SimRun.steps_then s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : List Node × List Node) =>
    (((y.1.getD 0 0, y.1.getD 1 0), x.2.1, x.2.2, y.2) : (Node × Node) × Node × List Node × List Node)
  have e : ftsSignM seed gd = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> ftsTreeM gd.pos.nat (gd.pos.uLog - 1) 0 (gd.owner 0) (x.1.map Prod.fst) := by
    rw [ftsSignM]
    refine bind_congr fun x => ?_
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hown : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt gd (r := 0) (by decide)
  have hLs : gd.pos.uLog - 1 + 1 = gd.pos.uLog := by omega
  have h64 : 2 ^ gd.pos.uLog ≤ 64 := by rcases hU with h | h | h <;> rw [h] <;> decide
  have htF : tF (gd.pos.uLog - 1) ≤ 5500 ∧ tK (gd.pos.uLog - 1) ≤ 5500 := by rcases hU with h | h | h <;> rw [h] <;> decide
  have hshE : gd.pos.uLog - 1 - 3 = gd.pos.sh := by unfold HTPos.uLog; omega
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> ftsTreeM gd.pos.nat (gd.pos.uLog - 1) 0 (gd.owner 0) (x.1.map Prod.fst)) (m₂ := 9 + tF (gd.pos.uLog - 1) + 20)
    (P₂ := fun u x _ t o c => Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1260), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.sh), (mnodeA 2, mnodeA 6), (0x4500, 0x4540),
        (0x5c200, 0x5c600), (0xa0000, 0xb0000), stk s 224] ∧
      NodeRegs t .x10 .x11 .x12 o.1.1 ∧ NodeRegs t .x13 .x14 .x15 o.1.2 ∧ NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1 ∧
      (∀ i < 46, NodeAt t (BitVec.ofNat 64 (slotA (1 + i))) (o.2.2.1.getD i 0)) ∧
      (∀ k < gd.pos.uLog, NodeAt t (BitVec.ofNat 64 (mnodeA (if k < gd.pos.sh then k else 2 + (k - gd.pos.sh)))) (o.2.2.2.getD k 0)) ∧ Cost c 5600 128) (by
    rintro u x c ⟨c, ⟨⟨pu, ⟨fb, hfb, u8, nu⟩, lu, u18, u21, ru, mu, gu, _, du⟩, _⟩, _, rfl⟩ _
    have hfb' : fb ≤ 0xa8000 ∧ 0xa0000 ≤ fb := by omega
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have mm : ∀ n, n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 → u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n a b c => by
      refine (getMem_frame mu (by omega) (rdR_out (w := 0) a b ?_ ?_ ?_ ?_ ?_ ?_)).trans (getMem_frame m1 (by omega) (near n 0 (by omega))) <;> (try unfold slotA) <;> omega
    have s2 := symRun_sound bI (bsAt 57 9 (by decide)) u pu trivial
    have r2 : RegsPreserved [.x5, .x8, .x20, .x22, .x23, .x24] u (bI.res.toState u) := SymState.regsPreserved rfl u _
    have m2 : ∀ a, (bI.res.toState u).getMem a = u.getMem a := fun a => rfl
    have w8 : (bI.res.toState u).getReg .x8 = BitVec.ofNat 64 (gd.pos.uLog - 1) := by
      change u.getMem 0x1118#64 + 18446744073709551615#64 = _
      rw [show u.getMem 0x1118#64 = _ from mm 0x1118 (by decide) (by decide) (by decide), show s.getMem (BitVec.ofNat 64 0x1118) = _ from hgd.uLog]
      rcases hU with h | h | h <;> rw [h] <;> rfl
    have w24 : (bI.res.toState u).getReg .x24 = BitVec.ofNat 64 gd.pos.nat := (mm 0x10e0 (by decide) (by decide) (by decide)).trans hgd.pos
    have w20 : (bI.res.toState u).getReg .x20 = BitVec.ofNat 64 0 := rfl
    have w22 : (bI.res.toState u).getReg .x22 = 0x30a0#64 := rfl
    have w23 : (bI.res.toState u).getReg .x23 = BitVec.ofNat 64 fb := u8
    have pw : (bI.res.toState u).pc = 0x256c#64 := rfl
    generalize bI.res.toState u = w at *
    have h4 := treeLoop fb (gd.pos.uLog - 1) (gd.owner 0) gd.pos.nat hfb (by omega) (by omega) (by omega) gd.pos.nat_lt (by rw [posSh_nat, hshE]) (gd.pos.uLog - 1) 0 (x.1.map Prod.fst) w (by omega)
      (by rw [List.length_map, lu, hLs]; rfl) (by rw [pow_zero, Nat.div_one, hLs]; exact hown) pw w8 ((r2 _ (by decide)).trans u18) w20
      (by rw [hLs]; exact (r2 _ (by decide)).trans u21) w22 w23 w24 (fun j hj => by
        rw [hLs] at hj
        have e : (x.1.map Prod.fst).getD j 0 = (x.1.getD j 0).1 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases x.1[j]? <;> rfl
        rw [e]; exact NodeAt.same m2 (nu j hj))
    rw [pow_zero, Nat.div_one] at h4
    refine SimRun.then_steps_var ((SimRun.steps_then s2 h4).map (fin x)) ?_
    rintro v o c ⟨y, ⟨c, ⟨pv, rv, mv, n1, n2, kv⟩, _, rfl⟩, rfl⟩ _
    rw [hshE, Nat.min_eq_left (Nat.zero_le _), Nat.zero_sub, Nat.add_zero] at mv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0xa0000 ∨ 0xb0000 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (fb, fb + 0x800), (mnodeA 0, mnodeA gd.pos.sh), (mnodeA 2, mnodeA 6)], n + w < x.1 ∨ x.2 ≤ n := fun n w a b c => by
      simp only [List.forall_mem_cons]
      exact ⟨a, by omega, by unfold mnodeA; omega, by unfold mnodeA; omega, fun _ h => absurd h List.not_mem_nil⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans (m2 a)
    have rsv : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v := ((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)
    have keep : ∀ n, q ≤ n → n < q + 80 → v.getMem (BitVec.ofNat 64 n) = t1.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
      refine (getMem_frame mwv (by omega) (out n 0 (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)) <;> (try unfold slotA) <;> omega
    obtain ⟨z, s5, pz, rz, mz, na, nb⟩ := runX v pv fb q (y.1.getD 0 0) (y.1.getD 1 0) s hfb hq (by omega) (by omega)
      (by rw [rv _ (by decide), r2 _ (by decide), ru _ (by decide)]; exact a2) ((rv _ (by decide)).trans w23) (n1 0 (by decide)) (n1 1 (by decide))
      (fun x hx => by
        have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
          simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
        exact (keep x.1 hx'.1 hx'.2).trans (v1 x hx))
      rsv
    refine ⟨20, 20, z, le_rfl, s5, ⟨pz, rz, fun a ha => ?_⟩, na, nb, ?_, fun i hi => ?_, fun k hk => ?_, ?_⟩
    · simp only [List.forall_mem_cons, stk] at ha
      obtain ⟨b1, b2, b3, b4a, b4b, b5, b6, b7, b8, _⟩ := ha
      have ea : a = BitVec.ofNat 64 a.toNat := (BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt a.isLt)).symm
      have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
      rw [mz, mwv a, mu a, m1 a (near a.toNat 0 (by omega))]
      · exact rdR_out (n := a.toNat) (w := 0) b1 b2 b5 b6 b7 (by omega) (by omega) (by omega)
      · simp only [List.forall_mem_cons]
        exact ⟨b1, by omega, b4a, b4b, fun _ h => absurd h List.not_mem_nil⟩
    · exact NodeAt.same mz (node_frame mwv (by decide) (out _ 16 (by decide) (by decide) (by decide)) (gu rfl))
    · exact NodeAt.same mz (node_frame mwv (by unfold slotA; omega) (out _ 16 (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega))
        (du i (by rw [eEnd15]; exact hi)))
    · have := n2 k (by omega); rw [Nat.zero_add, hshE] at this; exact NodeAt.same mz this
    · rw [hLs] at kv
      exact cost_mono (cost_add (cost_add (cost_steps (K := 9) le_rfl) kv) (cost_steps (K := 20) le_rfl)) (by omega) (by omega))
  refine h3.conseq ?_ ?_
  · change 14 + rF F 15 + _ ≤ _
    omega
  rintro t o c ⟨u, x, c1, c2, ⟨c', ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, g2, g3, g4, g5, g6, k2⟩, _, rfl⟩ _
  exact ⟨g1, g2, g3, g4, g5, g6, cost_mono (cost_add (cost_add (cost_steps (K := 14) le_rfl) k1) k2) (by change _ + rK 15 + _ ≤ _; omega) (by change _ + rB B 15 + _ ≤ _; omega)⟩

end ShrincsGolfCandidate.S2795.Machine.FtsSignP
