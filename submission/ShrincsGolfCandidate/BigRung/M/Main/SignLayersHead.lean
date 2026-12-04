import ShrincsGolfCandidate.BigRung.M.Main.SignLayersWords
import ShrincsGolfCandidate.BigRung.M.Main.SignLayersFrame
import ShrincsGolfCandidate.BigRung.M.Main.SignLayersSearch

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

structure Found (base : Word) (i : Fin LAYERS) (q n : ℕ) (digits : List ℕ) (s t : MachineState) : Prop where
  pc : t.pc = base + 400
  sp : t.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  index : t.getReg .x8 = BitVec.ofNat 64 i.val
  keyReg : t.getReg .x9 = BitVec.ofNat 64 q
  entry : t.getReg .x21 = LSearch.entryAddr i
  ctr : t.getReg .x18 = BitVec.ofNat 64 n
  bound : n < LAYER_CUTOFF
  len : digits.length = (layer i).chains
  valid : ∀ j < (layer i).chains, digits.getD j 0 < (layer i).radix
  xd : ∀ j < (layer i).chains, t.getByte (M.Dig.DECODE.xdAddr j) = BitVec.ofNat 8 (digits.getD j 0)
  same : Same s t

theorem head_search {image : Image} (B : Blocks image) (H : Hash) (sk : SecretKey) (idx : ℕ)
    (i : Fin LAYERS) (msg : BitVec 128) (s : MachineState) (hs : Inv B.search.entry sk idx i.val msg s) :
    let q := keyIndex idx i
    let p := searchProg i q msg
    ∃ t k c, Reaches H image s t k c (qtrace H p) ∧ k ≤ LAYER_CUTOFF * 200 + 17 ∧
      c ≤ LAYER_CUTOFF * 472 + 20 ∧
      ((eval H p = none ∧ LSearch.Fail (image := image) t) ∨
       ∃ n digits, eval H p = some (n, digits) ∧ Found B.search.entry i q n digits s t) := by
  intro q p
  have he := setup_entry hs.sp hs.index
  have hq := setup_q hs.fixed he
  have hpc : s.pc = B.search.entry + 304 := by simpa [Nat.ne_of_lt i.isLt] using hs.pc
  obtain ⟨r, st, pc, ctr, ent, qr, index, sp, hm⟩ := B.setup s hpc (by rw [he]; exact (table_access i).1)
  have same : Same s r := fun a ha => by rw [hm, if_neg (saved_ne_header ha)]
  have fix := hs.fixed.transfer (fun a ha => same a (Or.inl ha))
  have pre : LSearch.Pre i (BitVec.ofNat 40 q) msg r := by
    refine ⟨ent.trans he, fix.loaded, ?_, ?_, ?_, fix.db 0 (by decide), fix.db 1 (by decide), fix.db 2 (by decide), fix.db 3 (by decide)⟩
    · rw [hm, if_pos rfl, hs.index, hq]; exact header i q (q_lt hs.fixed.idxBound i)
    · rw [hm, if_neg (by decide)]; exact hs.msgLo
    · rw [hm, if_neg (by decide)]; exact hs.msgHi
  obtain ⟨t,k,c,ht,hk,hc,res⟩ := search_bounded B.search H i q msg r pre pc ctr
  refine ⟨t,13+k,16+c, ((Reaches.of_steps st).trans ht).of_eq rfl rfl rfl, by omega, by omega, ?_⟩
  rcases res with h | ⟨n,digits,ev,bound,len,valid,xd,ok⟩
  · exact Or.inl h
  · exact Or.inr ⟨n,digits,ev,ok.pc,(ok.regs .x2 (by decide)).trans (sp.trans hs.sp),
      (ok.regs .x8 (by decide)).trans (index.trans hs.index), (ok.regs .x9 (by decide)).trans (qr.trans hq),
      (ok.regs .x21 (by decide)).trans (ent.trans he), ok.ctr,bound,len,valid,xd,same_trans same (same_search ok.mem)⟩

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.head_search
