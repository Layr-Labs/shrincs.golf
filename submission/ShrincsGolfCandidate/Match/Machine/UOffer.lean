-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): `wots_pad`: the 4 words after `hlpEmitVar` (0x1ec0) hold twins words 87..89 and `j 0x2680`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. The verifier retains the 53 instructions through the unrank return.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Preserve the aggregate length of the two shared routines. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.S54F.Correct
import ShrincsGolfCandidate.Match.BudCode
namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
abbrev Off (α : Type) : Type := Option (α × BitVec 256) ⊕ (Nat × Nat)
def offM (c : Ctx) (A : Judge) (k : Nat) : List (VT × VT) → Nat → Nat → OracleComp HashSpec (Off (VT × VT))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offM c A k ps (n - 1) (A.left j a)
variable {c : Ctx} {A : Judge} {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))} {b : Nat} {tl tr : Tr} {k : Nat}
theorem PSt.pick_val (st : PSt) (j : Nat) : (st.pick j).val = st.at' j := by cases st <;> rfl
theorem fillM_wait {nl nr : St → OracleComp HashSpec (Option VT × St)} {H : Half} (h : H.q ≠ []) (fuel : Nat) : fillM b nl nr fuel H = pure (true, H) := by
  have e : H.q.isEmpty = false := by simpa using h
  cases fuel <;> simp [fillM, e]
theorem tryM_off (H : Half) : ∀ (q : List (VT × VT)) (n j : Nat), 1 ≤ n →
    tryM c A rest b tl tr k n j { H with q := q } = (offM c A k q n j >>= fun
      | .inl o => pure (o.map Prod.fst)
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] })
  | [], n, j, _ => by simp [offM]
  | p :: q, n + 1, j, _ => by
    simp only [tryM, offM]
    rw [fillM_wait (by simp), pure_bind, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : A.stop j a = true
      · simp [h1, h2]
      · cases n with
        | zero => simp [h1, h2, tryM]
        | succ n => simp only [h1, h2]; simpa using tryM_off H q (n + 1) (A.left j a) (by omega)
theorem offM_offP (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat),
    offM c A k (ps.map fun p => (l.pick p.1, r.pick p.2)) n j = (offP c A k l r ps n j >>= fun
      | .inl o => pure (.inl (o.map fun x => ((l.pick x.1.1, r.pick x.1.2), x.2)))
      | .inr y => pure (.inr y))
  | [], n, j => by simp [offM, offP]
  | p :: ps, n, j => by
    simp only [List.map_cons, offM, offP, PSt.pick_val, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offM_offP l r ps (n - 1) (A.left j a)
theorem tryM_offP (H : Half) (l r : PSt) (ps : List (Nat × Nat)) (n j : Nat) (hn : 1 ≤ n) (hq : H.q = ps.map fun p => (l.pick p.1, r.pick p.2)) :
    tryM c A rest b tl tr k n j H = (offP c A k l r ps n j >>= fun
      | .inl o => pure (o.map fun x => (l.pick x.1.1, r.pick x.1.2))
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] }) := by
  have e : H = { H with q := ps.map fun p => (l.pick p.1, r.pick p.2) } := by rw [← hq]
  rw [e, tryM_off H _ n j hn, offM_offP, bind_assoc]
  refine bind_congr fun y => ?_
  rcases y with (_ | x) | y <;> simp
theorem accU_none {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} (h : decodeHWotsTarget y cr a = none) (j : Nat) :
    Scheme.accU ok y cr a = false ∧ (Scheme.accU ok y cr).stop j a = false ∧ (Scheme.accU ok y cr).left j a = j := by
  simp [Scheme.accU, Judge.stop, Judge.left, h]
theorem accU_some {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget y cr a = some ds) (j : Nat) :
    Scheme.accU ok y cr a = ok ds ∧ (ok ds = false → (Scheme.accU ok y cr).stop j a = (j == 0) ∧ (Scheme.accU ok y cr).left j a = j - 1) := by
  refine ⟨by simp [Scheme.accU, h], fun e => ?_⟩
  simp [Scheme.accU, Judge.stop, Judge.left, h, e]
end ShrincsGolfCandidate.S2769
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z
set_option maxRecDepth 8000
abbrev UB : Nat := 0x4900
abbrev ub (s : MachineState) (k : Nat) : Word := s.getMem (BitVec.ofNat 64 (UB + k))
structure Up where
  y : Nat
  tree : Nat
  lf : Nat
  cr : Nat
  m : Nat
structure UpOK (U : Up) : Prop where
  y : 0 ≤ U.y ∧ U.y < 4
  lf : U.lf < 4096
  cr : U.cr < 2 ^ 64
  m : U.m % 8 = 0 ∧ U.m + 128 ≤ 2 ^ 24
structure UFix (U : Up) (s : MachineState) : Prop where
  hd : ub s 0 = BitVec.ofNat 64 (TAG_H_WOTS + U.y * 2 ^ 8 + U.lf * 2 ^ 12)
  tree : ub s 8 = BitVec.ofNat 64 U.tree
  z6 : ub s 48 = 0#64
  z7 : ub s 56 = 0#64
  cr : ub s 96 = BitVec.ofNat 64 U.cr
  m : ub s 104 = BitVec.ofNat 64 U.m
  mt : MetaAt s (BitVec.ofNat 64 U.m) U.y
  dp : DpInMem s (dpA U.y) (htW U.y) (htV U.y)
structure OC (U : Up) (pt : Nat) (s : MachineState) : Prop where
  t0 : s.getReg .x5 = 0#64
  a0 : s.getReg .x10 = BitVec.ofNat 64 UB
  a1 : s.getReg .x11 = 64#64
  a2 : s.getReg .x12 = BitVec.ofNat 64 (UB + 64)
  a3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX U.y % 2 ^ 64)
  a4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX U.y / 2 ^ 64)
  a5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM U.y)
  a6 : s.getReg .x16 = BitVec.ofNat 64 pt
  a7 : s.getReg .x17 = BitVec.ofNat 64 U.cr
  s1 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)
  s7 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)
  s11 : s.getReg .x27 = BitVec.ofNat 64 UB
def msgQ (U : Up) (pt : Nat) (v w : Node) : Query := if pt = UB + 32 then wireHWots U.y U.tree U.lf 0 v w else wireHWots U.y U.tree U.lf 0 w v
def fixA (pt : Nat) : Nat := if pt = UB + 32 then UB + 16 else UB + 32
def offClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x28, .x29, .x30, .x31]
def offR (F pt : Nat) : List (Nat × Nat) := [(pt, pt + 16), (UB + 64, UB + 96), (UB + 120, UB + 128), (0x1260, 0x1310), (F - 48, F), (F + 136, F + 144)]
abbrev cW1 : Nat := 13800
structure UAt (T : Tab) (U : Up) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  n : ub s 112 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64
  tb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb
structure TabU (T : Tab) : Prop where
  r1 : T.w 0 1 = BitVec.ofNat 64 T.R
  r2 : T.w 0 2 = if T.few then 127#64 else 0#64
structure LoopU (T : Tab) (U : Up) (h : HalfP) (e : Nat) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (if h.s % 2 = 1 then UB + 32 else UB + 16) s
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s8 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1)
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 (T.eb (2 + h.s % 2))
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s (T.eb (2 + h.s % 2)) ps
  fx : Val s (if h.s % 2 = 1 then UB + 16 else UB + 32) ((if h.s % 2 = 1 then h.l else h.r).at' e)
  i : ub s 128 = BitVec.ofNat 64 e
  pt : ub s 136 = BitVec.ofNat 64 (if h.s % 2 = 1 then UB + 32 else UB + 16)
  n1 : 1 ≤ n
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64
def prU (st e x : Nat) : Nat × Nat := if st % 2 = 1 then (e, x) else (x, e)
theorem msgQ_ask {U : Up} {c : Ctx} {k : Nat} (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (h : HalfP) (e x : Nat) :
    msgQ U (if h.s % 2 = 1 then UB + 32 else UB + 16) ((if h.s % 2 = 1 then h.l else h.r).at' e) ((if h.s % 2 = 1 then h.r else h.l).at' x) =
      c.ask k 0 0 (h.l.at' (prU h.s e x).1) (h.r.at' (prU h.s e x).2) := by
  unfold msgQ prU
  by_cases h1 : h.s % 2 = 1
  · simp [h1, hc]
  · simp [h1, hc]
end ShrincsGolfCandidate.S2769.Machine.Sr.UO
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Scheme
def wotsBody (pre mid post : List (BitVec 32)) :=
  pre ++ (CODE_divmod_128_64 ++ (mid ++ (halfCode ++ (unrankCode ++ post))))
def wotsBase (pre : List (BitVec 32)) := mainEntry + BitVec.ofNat 64 (4 * pre.length)
private theorem leftCode {im : Image} {p : Word} {a b : List (BitVec 32)}
    (h : CodeAt im p (a ++ b)) : CodeAt im p a := by
  have hc := CodeAt.sub h 0 a.length (by simp)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, List.drop_zero, List.take_left] using hc
private theorem rightCode {im : Image} {p : Word} {a b : List (BitVec 32)}
    (h : CodeAt im p (a ++ b)) : CodeAt im (p + BitVec.ofNat 64 (4 * a.length)) b := by
  have hc := CodeAt.sub h a.length b.length (by simp)
  rwa [List.drop_left, List.take_length] at hc
variable (pre mid post : List (BitVec 32)) (extra : List Byte)
theorem wots_length (hm : mid.length = 206) :
    (wotsBody pre mid post).length = pre.length + 330 + post.length := by
  simp only [wotsBody, List.length_append, hm, show CODE_divmod_128_64.length = 18 by rfl,
    show unrankCode.length = 66 by rfl, show halfCode.length = 40 by rfl]
  omega
theorem wots_byteSize (hm : mid.length = 206) :
    (convertImage (wotsBody pre mid post) extra).byteSize =
      129796 + 4 * (pre.length + post.length) + extra.length := by
  rw [convert_byteSize, wots_length pre mid post hm]
  omega
theorem wots_code (hm : mid.length = 206) (hb : pre.length + 330 + post.length < 2 ^ 32) :
    WotsAt (convertImage (wotsBody pre mid post) extra) (wotsBase pre) := by
  have hc := main_code (wotsBody pre mid post) extra (by rw [wots_length pre mid post hm]; exact hb)
  have div := rightCode (a := pre) hc
  have half := rightCode (a := mid) (rightCode (a := CODE_divmod_128_64) div)
  rw [hm, BitVec.add_assoc] at half
  have un := rightCode (a := halfCode) half
  rw [BitVec.add_assoc] at un
  have half' : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x380#64) halfCode := by
    convert leftCode half using 2
    rw [show (72#64 : Word) + 824#64 = 0x380#64 from by decide]
  refine ⟨leftCode div, ?_, half'⟩
  have full : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x420#64) unrankCode := by
    convert leftCode un using 2
    rw [show ((72#64 : Word) + 824#64) + 160#64 = 0x420#64 from by decide]
  have cut := CodeAt.sub full 0 51 (by decide)
  simpa only [unrankCore, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 by rfl,
    BitVec.add_zero, List.drop_zero] using cut
theorem wots_tail (hm : mid.length = 206) (hb : pre.length + 330 + post.length < 2 ^ 32) :
    CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x420#64 + BitVec.ofNat 64 (4 * 51)) hlpEmitVar := by
  have hc := main_code (wotsBody pre mid post) extra (by rw [wots_length pre mid post hm]; exact hb)
  have div := rightCode (a := pre) hc
  have half := rightCode (a := mid) (rightCode (a := CODE_divmod_128_64) div)
  rw [hm, BitVec.add_assoc] at half
  have un := rightCode (a := halfCode) half
  rw [BitVec.add_assoc] at un
  have full : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x420#64) unrankCode := by
    convert leftCode un using 2
    rw [show ((72#64 : Word) + 824#64) + 160#64 = 0x420#64 from by decide]
  have cut := CodeAt.sub full 51 11 (by decide)
  have h : (unrankCode.drop 51).take 11 = hlpEmitVar := rfl
  rw [h] at cut
  exact cut
/-- Yukon R-w2+: `unrankCode` words 64..67 (after `hlpEmitVar`, 0x1ec0) hold twins words 87..89 and `j 0x2680`. -/
theorem wots_pad (hm : mid.length = 206) (hb : pre.length + 330 + post.length < 2 ^ 32) :
    CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x420#64 + BitVec.ofNat 64 (4 * 62)) [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
  have hc := main_code (wotsBody pre mid post) extra (by rw [wots_length pre mid post hm]; exact hb)
  have div := rightCode (a := pre) hc
  have half := rightCode (a := mid) (rightCode (a := CODE_divmod_128_64) div)
  rw [hm, BitVec.add_assoc] at half
  have un := rightCode (a := halfCode) half
  rw [BitVec.add_assoc] at un
  have full : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + 0x420#64) unrankCode := by
    convert leftCode un using 2
    rw [show ((72#64 : Word) + 824#64) + 160#64 = 0x420#64 from by decide]
  have cut := CodeAt.sub full 62 4 (by decide)
  have h : (unrankCode.drop 62).take 4 = [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := rfl
  rw [h] at cut
  exact cut
/-- Yukon XO: the SRB words of the batch match code (67), for the base layout's dead copy in [0x1afc,0x1c48). -/
def batchMatchCodeU : List (BitVec 32) := [
  0x09458c63#32, 0x0005d603#32, 0xfff60793#32, 0x00f80833#32, 0x00381813#32,
  0x010507b3#32, 0x0007b683#32, 0x0087b703#32, 0x0044e303#32, 0x0304b383#32, 0x0266f6b3#32,
  0x02677733#32, 0x02770733#32, 0x00d70733#32, 0x02677733#32, 0x00c4e303#32, 0x00371713#32,
  0x00e30333#32, 0x00289393#32, 0x00730e33#32, 0x0043c393#32, 0x00730333#32, 0x00030e13#32,
  0x004e6303#32, 0x03031393#32, 0x0303d393#32, 0x0077aa23#32, 0x01035313#32, 0x0013be93#32,
  0x40660f33#32, 0x03df0f33#32, 0x01e30333#32, 0x01031313#32, 0x00c36333#32, 0x006e2223#32,
  0x00258593#32, 0xf6dff06f#32, 0x000a8513#32, 0x000c0613#32, 0x00000893#32, 0x06060463#32,
  0xfff60793#32, 0x00179813#32, 0x00f80833#32, 0x00381813#32, 0x010507b3#32, 0x0007b683#32,
  0x0087b703#32, 0x0044e303#32, 0x0304b383#32, 0x0266f6b3#32, 0x02677733#32, 0x02770733#32,
  0x00d70733#32, 0x02677733#32, 0x00c4e303#32, 0x00371713#32, 0x00e30333#32, 0x00289393#32,
  0x00730e33#32, 0x0043c393#32, 0x00730333#32, 0x00035383#32, 0x00039863#32, 0x0147e603#32,
  0xf9dff06f#32]
def fallbackMid (resume exits : List (BitVec 32)) :=
  Sr.CODE_sort ++ (Sr.Packed.batchUsableCode ++ (resume ++ (batchMatchCodeU ++ exits)))
def fallbackSort (pre : List (BitVec 32)) := wotsBase pre + 72#64
def fallbackScan (pre : List (BitVec 32)) := fallbackSort pre + 288#64
def fallbackRoot (pre resume : List (BitVec 32)) :=
  fallbackScan pre + 60#64 + BitVec.ofNat 64 (4*resume.length)
variable (resume exits : List (BitVec 32))
theorem fallback_length (space : resume.length + exits.length = 53) :
    (fallbackMid resume exits).length = 206 := by
  simp only [fallbackMid,List.length_append,show Sr.CODE_sort.length = 72 from rfl,
    show Sr.Packed.batchUsableCode.length = 15 from rfl,
    show batchMatchCodeU.length = 66 from rfl]
  omega
theorem fallback_code (space : resume.length + exits.length = 53)
    (hb : pre.length + 330 + post.length < 2 ^ 32) :
    let image := convertImage (wotsBody pre (fallbackMid resume exits) post) extra
    CodeAt image (fallbackSort pre) Sr.CODE_sort ∧
    CodeAt image (fallbackScan pre) Sr.Packed.batchUsableCode ∧
    CodeAt image (fallbackScan pre + 60#64) resume ∧
    CodeAt image (fallbackRoot pre resume) batchMatchCodeU ∧
    CodeAt image (fallbackRoot pre resume + 268#64) exits ∧ WotsAt image (wotsBase pre) := by
  have hm := fallback_length resume exits space
  have hc := main_code (wotsBody pre (fallbackMid resume exits) post) extra
    (by rw [wots_length pre _ post hm]; exact hb)
  have mid := leftCode (a := fallbackMid resume exits)
    (rightCode (a := CODE_divmod_128_64) (rightCode (a := pre) hc))
  have scan := rightCode (a := Sr.CODE_sort) mid
  have rest := rightCode (a := Sr.Packed.batchUsableCode) scan
  have root := rightCode (a := resume) rest
  exact ⟨leftCode mid,leftCode scan,leftCode rest,leftCode root,
    rightCode (a := batchMatchCodeU) root,wots_code pre _ post extra hm hb⟩
private theorem loaded_suffix {s : MachineState} {data tail : List Byte} {base addr n : Nat}
    (h : DataAt data base s) (ha : base + n = addr) (hn : n % 8 = 0)
    (ht : data.drop n = tail) : DataAt tail addr s := by
  subst tail addr
  intro i hi
  rw [List.length_drop] at hi
  have hw := h (n/8 + i) (by omega)
  rw [show 8 * (n/8 + i) = n + 8*i by omega, ← Nat.add_assoc, ← List.drop_drop] at hw
  exact hw
theorem loaded_ro (body : List (BitVec 32)) (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    {s : MachineState} (h : DataAt (convertImage body extra).data (dataBase (convertImage body extra)) s) :
    RodataAt s := by
  obtain ⟨_, _, _, addr, suffix⟩ := linked (conversions body) extra he ha
  change dataBase (convertImage body extra) + 74624 + extra.length = RO_SEARCH_F at addr
  change (convertImage body extra).data.drop (74624 + extra.length) = _ at suffix
  apply loaded_suffix (n := (74624 + extra.length) + (1728 + 32)) h
  · unfold RO_SEARCH_F RO_OFFERS RO_FOLD_ODD at addr
    unfold RO_FOLD_ODD
    omega
  · omega
  · rw [← List.drop_drop, suffix, ← fTables_length, ← show offerBytes.length = 32 from rfl]
    change (fTables ++ (offerBytes ++ verifyData)).drop _ = verifyData
    rw [← List.append_assoc, ← List.length_append, List.drop_left]
structure OfferMeta (s : MachineState) (l : Fin 4) : Prop where
  len : s.getMem (wotsMetaAddress l + 24#64) = BitVec.ofNat 64 (htL l)
  width : s.getMem (wotsMetaAddress l + 32#64) = BitVec.ofNat 64 (htW l)
  carry : s.getMem (wotsMetaAddress l + 48#64) = BitVec.ofNat 64 (htCarryT l)
  limit : s.getMem (wotsMetaAddress l + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  low : s.getMem (wotsMetaAddress l + 72#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  high : s.getMem (wotsMetaAddress l + 80#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  barrett : s.getMem (wotsMetaAddress l + 88#64) = BitVec.ofNat 64 (htBarrettM l)
private def offerRow := (dataSections.getD 18 (0, [])).2
private def offerField (l : Fin 4) (j : Nat) :=
  bytesToWordLE ((offerRow.drop (8 * (16 * l.val + j))).take 8)
set_option maxRecDepth 4096 in
private theorem offer_fields (l : Fin 4) :
    offerField l 4 = BitVec.ofNat 64 (htW l) ∧ offerField l 6 = BitVec.ofNat 64 (htCarryT l) ∧
    offerField l 8 = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) ∧
    offerField l 9 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) ∧
    offerField l 10 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    offerField l 11 = BitVec.ofNat 64 (htBarrettM l) := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
set_option maxRecDepth 4096 in
theorem offer_meta {s : MachineState} (h : RodataAt s) (l : Fin 4) : OfferMeta s l := by
  have sectionAt : (RO_META, offerRow) ∈ dataSections :=
    List.mem_of_getElem? (l := dataSections) (i := 18) rfl
  have field (j : Nat) (hj : j < 16) :
      s.getMem (wotsMetaAddress l + BitVec.ofNat 64 (8 * j)) = offerField l j := by
    have := l.isLt
    have step := h.section sectionAt (16 * l.val + j) (by rw [show offerRow.length = 1424 by rfl]; omega)
    rw [wotsMetaAddress, bv_ofNat_add,
      show RO_META + 128 * l.val + 8 * j = RO_META + 8 * (16 * l.val + j) by omega]
    exact step
  obtain ⟨w, c, lim, lo, hi, b⟩ := offer_fields l
  exact ⟨(h.wotsMeta l).length, (field 4 (by decide)).trans w, (field 6 (by decide)).trans c,
    (field 8 (by decide)).trans lim, (field 9 (by decide)).trans lo,
    (field 10 (by decide)).trans hi, (field 11 (by decide)).trans b⟩
theorem ro_frame {s t : MachineState} {rs : List (Nat × Nat)} (h : RodataAt s)
    (mem : MemEqOutside rs s t) (below : ∀ r ∈ rs, r.2 ≤ RO_FOLD_ODD) : RodataAt t := by
  intro i hi
  rw [mem _ (fun r hr => Or.inr ((below r hr).trans ?_)), h i hi]
  rw [verifyData_length] at hi
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold RO_FOLD_ODD; omega)]
  omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
private theorem prefix_bit (r : S54F.Row) (c p d : Nat) :
    (foldPrefixMask r c d).testBit p = true ↔ ∃ j < d, r.schedule c j = p := by
  induction d with
  | zero => simp [foldPrefixMask]
  | succ d ih =>
    rw [foldPrefixMask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun ⟨j,hj,e⟩ => ⟨j,by omega,e⟩) (fun e => ⟨d,by omega,e⟩),
      fun ⟨j,hj,e⟩ => if h : j < d then Or.inl ⟨j,h,e⟩ else Or.inr (by rwa [← show j = d by omega])⟩
def offerMask (r : S54F.Row) (ds : List Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i =>
    acc ||| foldPrefixMask r (r.plain+i) (ds.getD (r.plain+i) 0)) 0
theorem offerMask_bit (r : S54F.Row) (ds : List Nat) (n p : Nat) :
    (offerMask r ds n).testBit p = true ↔
      ∃ c < r.plain+n, r.plain ≤ c ∧ ∃ j < ds.getD c 0, r.schedule c j = p := by
  induction n with
  | zero => simp [offerMask]; omega
  | succ n ih =>
    have step : offerMask r ds (n+1) = offerMask r ds n |||
        foldPrefixMask r (r.plain+n) (ds.getD (r.plain+n) 0) := by
      rw [offerMask, List.range_succ, List.foldl_append]; rfl
    rw [step, Nat.testBit_or, Bool.or_eq_true, ih, prefix_bit]
    constructor
    · rintro (⟨c,hc,lo,e⟩|e)
      · exact ⟨c,by omega,lo,e⟩
      · exact ⟨_,by omega,by omega,e⟩
    · rintro ⟨c,hc,lo,e⟩
      by_cases h : c < r.plain+n
      · exact Or.inl ⟨c,h,lo,e⟩
      · exact Or.inr (by rwa [← show c = r.plain+n by omega])
theorem offerMask_covers (r : S54F.Row) (ds : List Nat)
    (valid : r.Valid (fun c => ds.getD c 0)) :
    offerMask r ds 9 = 2^(r.m+3)-1 ↔ r.Covers (fun c => ds.getD c 0) := by
  rw [S54F.Row.covers_iff valid]
  constructor
  · intro eq p hp
    apply (offerMask_bit r ds 9 p).mp
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  · intro cov
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : p < r.m+3
    · rw [decide_eq_true h]
      exact (offerMask_bit r ds 9 p).mpr (cov p h)
    · rw [decide_eq_false h, Bool.eq_false_iff]
      intro bit
      obtain ⟨c,_,lo,j,_,e⟩ := (offerMask_bit r ds 9 p).mp bit
      exact h (e ▸ (r.earlier lo j).1)
theorem offerMask_skip (l : Fin 4) (rk : Nat) (hrk : rk < N_HTX l) :
    offerMask (S54F.package91 l) (unrankWots l rk) 9 = 2^((S54F.package91 l).m+3)-1 ↔
      skipOK l (unrankWots l rk) = true := by
  rw [skipOK_iff]
  exact offerMask_covers _ _ ((wotsOK_iff l _).mp (Bud.unrankWots_ok l.isLt hrk)).2
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
