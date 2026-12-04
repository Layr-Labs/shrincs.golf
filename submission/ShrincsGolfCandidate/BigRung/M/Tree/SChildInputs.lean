import ShrincsGolfCandidate.BigRung.M.Tree.SChildBlocks
import ShrincsGolfCandidate.BigRung.M.Tree.OtsKeyWords

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved CB)

theorem af_lt {tag gc g idx : ℕ} (ht : tag < 256) (hc : gc < 512) (hg : g < 8) (hi : idx < 2^39) :
    wordAF tag gc g idx < 2^64 := by unfold wordAF; omega

theorem af_tag {tag gc g idx : ℕ} (ht : tag < 256) (hc : gc < 512) (hg : g < 8) (hi : idx < 2^39) :
    word (wordAF 0 gc g idx) ||| word tag = word (wordAF tag gc g idx) := by
  apply eq_ofNat_of_toNat
  have val := toNat_ofNat_lt (af_lt (by decide : 0 < 256) hc hg hi)
  rw [or_toNat _ _ 8 (by rw [val]; unfold wordAF; omega) (by rw [toNat_ofNat_lt (by omega)]; exact ht), val,
    toNat_ofNat_lt (by omega)]
  unfold wordAF; omega

theorem af_init {gc idx : ℕ} (hc : gc < 512) (hi : idx < 2^39) :
    (word idx <<< 24 ||| word gc <<< 8) = word (wordAF 0 gc 0 idx) := by
  have i : (word idx <<< 24).toNat = idx * 2^24 := by rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have c : (word gc <<< 8).toNat = gc * 2^8 := by rw [shl_toNat _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  apply eq_ofNat_of_toNat
  rw [or_toNat _ _ 24 (by rw [i]; simp) (by rw [c]; omega), i, c]; unfold wordAF; omega

theorem af_next (gc g idx : ℕ) : word (wordAF 0 gc g idx) + 1048576 = word (wordAF 0 gc (g+1) idx) := by
  rw [show (1048576 : Word) = word 1048576 from rfl, BitVec.ofNat_add_ofNat]; congr 1; unfold wordAF; omega

theorem wordval {n : ℕ} (hn : n < 2^64) : (word n).toNat = n := toNat_ofNat_lt hn

theorem zero_pad {s : MachineState} {w c p : ℕ} {v : BitVec 129} (h : cbWords s = buffer w c p v) :
    s.getMem 176 = 0 ∧ s.getMem 184 = 0 := (cb_parts h).2.2.2

def seedRegs : List Reg := [.x5,.x6,.x10,.x11,.x12,.x17,.x30,.x31]

theorem seedStart {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) {c ws wc : ℕ} {sk : SecretKey}
    (pc : s.pc = B.entry + 52) (cn : s.getReg .x26 = word c) (hc : c < 3) (skEq : skOf s = sk)
    (tag6 : s.getReg .x24 ||| 6 = word ws) (tag7 : s.getReg .x24 ||| 7 = word wc) (wsOk : ws < 2^64)
    (pad : s.getMem 176 = 0 ∧ s.getMem 184 = 0) :
    ∃ t, Reaches H image s t 28 157 (qtrace H (chainStart ws c sk)) ∧ t.pc = B.entry + 76 ∧
      t.getReg .x17 = 0 ∧ cbWords t = buffer wc c 0 (eval H (chainStart ws c sk)) ∧
      RegsPreserved s t seedRegs ∧ ∀ a, ¬ CB.contains a → t.getMem a = s.getMem a := by
  obtain ⟨f, setup, fp, fa, fc, fl, fr, fm⟩ := B.callSeed s pc
  obtain ⟨u, run, up, post⟩ := SEED.contract B.seed H f fp (by unfold SEED.Pre; rw [fl]; exact B.evenSeed)
  obtain ⟨t, afterS, tp, zero, tr, tm⟩ := B.afterSeed u (up.trans fl)
  have q : SEED.query f = seedQuery ws c sk := by
    rw [SEED.query, SEED.seedWords, fa, fc, tag6, cn, fm, fm, fm, fm, fm, fm, pad.1, pad.2,
      query_seed s _ c (by omega), skEq, wordval wsOk]
  have regs := fr.trans post.regs
  refine ⟨t, (((Reaches.of_steps setup).trans run).trans (Reaches.of_steps afterS)).of_eq rfl rfl (by simp [chainStart, q]),
    tp, zero, ?_, widen (regs.trans tr) (by decide), ?_⟩
  · have eq := post.cb
    simp only [cbWords_eq, List.cons.injEq, and_true] at eq
    rw [buffer, ← stepW_eq _ _ _ _ (by omega) (by decide), chainStart, eval_ask_bind, eval_pure, stepW_T129, cbWords_eq]
    simp only [tm, BitVec.reduceEq, if_true, if_false, eq.2.1, eq.2.2.1, eq.2.2.2.1,
      eq.2.2.2.2.1, eq.2.2.2.2.2.1, eq.2.2.2.2.2.2.1, eq.2.2.2.2.2.2.2, fc, cn, fm, pad.1, pad.2, regs _ (by decide : Reg.x24 ∉ _),tag7]
    rw [q]
  · intro a ha; rw [tm, if_neg (by rintro rfl; exact ha (by decide)), post.frame a ha, fm]

theorem readDigit {image : Image} {group : Bool} (B : DigitBlocks image group) (s : MachineState)
    (yes : Bool) {g c : ℕ} (pc : s.pc = B.entry) (hg : g < 7) (hc : c < 4)
    (rg : s.getReg .x25 = word g) (rc : group = false → s.getReg .x26 = word c)
    (flag : s.getReg .x16 = word yes.toNat) (start : s.getReg .x17 = 0) :
    ∃ t, Steps image s (1+(if group then 2 else 3)*yes.toNat) (1+(if group then 2 else 3)*yes.toNat) t ∧
      t.pc = B.entry + (if group then 12 else 16) ∧
      t.getReg .x17 = (if yes then (s.getByte (word (1392 + 4*g + (if group then 3 else c)))).setWidth 64 else 0) ∧
      RegsPreserved s t [.x6,.x17] ∧ Same s t := by
  have cond := B.test s pc
  cases yes with
  | false => rw [flag] at cond; exact ⟨_, cond, rfl, start, fun _ _ => rfl, fun _ => rfl⟩
  | true =>
    rw [flag] at cond
    let b := s.setPC (B.entry + 4)
    obtain ⟨u,haddr,up,ua,ur,um⟩ := B.addr b rfl
    have ae : u.getReg .x6 + signExtend12 (if group then 1395 else 1392) = word (1392 + 4*g + (if group then 3 else c)) := by
      rw [ua]; cases group <;> simp only [indexWord, b, Bool.false_eq_true, if_false, if_true,
        MachineState.getReg_setPC,rg, show signExtend12 1392 = word 1392 from rfl,show signExtend12 1395 = word 1395 from rfl]
      · rw [rc rfl]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have valid : accessValid (word (1392 + 4*g + (if group then 3 else c))) 1 = true := by
      cases group <;> simp [accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_ofNat] <;> omega
    have load := M.Lib.Steps.lbu (B.load u up) (ae ▸ valid)
    have run := (cond.trans haddr).trans load
    refine ⟨_, run.of_eq (by cases group <;> rfl) (by cases group <;> rfl), ?_, ?_, ?_, fun a => um a⟩
    · change u.pc + 4 = _; rw [up]; cases group <;> simp [BitVec.add_assoc]
    · change (u.getByte _).setWidth 64 = _; rw [ae]; unfold MachineState.getByte; rw [um]; rfl
    · intro r hr; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by rintro rfl; exact hr (by decide)),
        ur _ (fun h => hr (by simpa using Or.inl (List.mem_singleton.1 h) : r ∈ [.x6,.x17]))]; rfl

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.seedStart
#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.readDigit
