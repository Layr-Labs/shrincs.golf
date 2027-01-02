-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.FeedRead
import ShrincsGolfCandidate.CamusText.MathBlocks

-- ShrincsGolfCandidate.SignerFeedSources
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

structure Sources (s : MachineState) (r : Salt) (d : Draw) (o : Openings) : Prop
    extends Crown.Ready s d o where
  salt₀ : rd s 4104=saltLo r
  salt₁ : rd s 4112=saltHi r

theorem change_fields (a : LoadedAt s draw) (m : Frame s t) : LoadedAt t draw :=
  a.copy (by
    have : 2832≤params ∧ paramsEnd<2^64:=by decide
    intro i l r _ _;exact m i (by omega) (by omega))

def pointSide (l : Layer):=Passage.coords l ++ ShortDebit.reserve (Passage.targetReg l) 26
def sideCode (l : Layer):=pointSide l ++ loadThree.code

theorem point_side (a : LoadedAt s draw) (l : Layer) :
    Pointed s (pointSide l) 38 (goalAt draw.pos l):=by
  intro h t e
  obtain ⟨r,p,_,m,_⟩:=Passage.coords_run h (change_fields a e) l
  have z : ∀ i,rd ((Passage.targetReg l).next (Passage.setup t l)) i=rd t i:=by
    unfold Passage.targetReg;split <;> exact m
  have valid : (Passage.targetReg l).ok (Passage.setup t l) := by
    unfold Passage.targetReg;split
    · exact ⟨trivial,trivial,trivial,trivial,trivial⟩
    · exact trivial
  have fits : (Passage.targetReg l).cost + 14 + 2 ≤ 0 + 26 := by
    unfold Passage.targetReg;split
    · exact (show 20≤26 by decide)
    · exact (show 19≤26 by decide)
  have j := ShortDebit.run_reserve (a:=Passage.targetReg l) (p:=0) (q:=14) (n:=26)
    h valid (by decide) fits
  exact ⟨_,Runs.seq r j,z,Passage.target_reg p⟩

theorem side (a : Crown.Ready s draw result) (l : Layer) :
    NodeAt s (sideCode l) 43 (Wire.first result l).toNat:=by
  refine (point_side a.fields l).cell ?_ (a.first l)
  have e:=Turn.cache_bounds l
  rw [goalAt];split
  · unfold slot
    have : 2832 ≤ rowBase 3:=by decide
    omega
  · omega

theorem last (a : Crown.Ready s draw result) :
    NodeAt s (direct Crown.lastAt) 10 (Wire.last result).toNat:=
  direct_cell (by decide +kernel : FitsPage Crown.lastAt) (by decide) a.last

def linear (p i : Nat):=direct (p+32*i)

theorem chain (a : Crown.Ready s draw result) (e : i<131) :
    NodeAt s (linear output i) 10 (Wire.chainNode result i).toNat:=by
  have g : output=315392:=rfl
  have fixed : ∀ j : Fin 131, FitsPage (output+32*j.val):=by decide +kernel
  exact direct_cell (fixed ⟨i,e⟩) (by change 2832≤output+32*i;omega)
    (a.chains i (by rw [a.count];exact e))

theorem path (a : Crown.Ready s draw result) (e : i<36) :
    NodeAt s (linear Corridor.base i) 10 (Wire.pathNode result i).toNat:=by
  have g : Corridor.base=319616:=rfl
  have fixed : ∀ j : Fin 36, FitsPage (Corridor.base+32*j.val):=by decide +kernel
  exact direct_cell (fixed ⟨i,e⟩) (by change 2832≤Corridor.base+32*i;omega)
    (a.siblings i (by rw [a.size];exact e))

theorem read_salt (a : Sources s salt draw result) :
    Read s (direct 4104) 10 (w salt.toNat) (w (salt.toNat/2^64)) (rd s (4104+16)):=by
  have b:=direct_read (s:=s) (by decide +kernel : FitsPage 4104) (by unfold Room;decide)
  rw [a.salt₀,show 4104+8=4112 by decide,a.salt₁,saltLo] at b
  change Read _ _ _ (w (salt.toNat%2^64)) _ _ at b
  rw [w_mod] at b
  exact b

theorem nonce (e : i<5) (q : rd s (nonceAt i)=w x) :
    Read s (direct (nonceAt i)) 10 (w x) (rd s (nonceAt i+8)) (rd s (nonceAt i+16)):=by
  rw [← q]
  have fixed : ∀ j : Fin 5, FitsPage (nonceAt j.val):=by decide +kernel
  exact direct_read (s:=s) (fixed ⟨i,e⟩) (by change Room (nonceAt i);unfold Room nonceAt;omega)

theorem checked :
    (∀ l, Checked (sideCode l) 72) ∧ Checked (direct Crown.lastAt) 16 ∧
    Checked (direct 4104) 16 ∧ (∀ i : Fin 5, Checked (direct (nonceAt i.val)) 16) ∧
    (∀ i : Fin 131, Checked (linear output i.val) 16) ∧
    (∀ i : Fin 36, Checked (linear Corridor.base i.val) 16):=by
  unfold Checked;decide +kernel

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedStep
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def readStep (l : Code) (g : Pack) (_n : Nat) := (l++g.code)++Mill.prepaidDigit

structure Move (g : Pack) (k : Nat) (x y z : Word) (m d : Nat) : Prop where
  execute : ∀ h s, Runs h g.code s (g.next s) 11 2 0 0 0
  keep : ∀ s i,rd (g.next s) i=rd s i
  regs : ∀ s : MachineState,s.getReg .x5=x → s.getReg .x6=y → s.getReg .x7=z →
    (g.next s).getReg .x12=w m ∧ (g.next s).getReg .x13=w d

theorem Read.step (a : Read s l c z₀ z₁ z₂) (b : Move pack n z₀ z₁ z₂ mult cin)
    (e : mult < 2^64) (g : cin < mult) :
    Action s (readStep l pack n) (c+n+7228) (scale cin mult):=by
  intro h t x f held
  obtain ⟨u,r,m,x₀,x₁,x₂⟩:=a h f
  let v := pack.next u
  have same (i : Nat) : rd v i = rd t i := (b.keep u i).trans (m i)
  have eq : Mill.words v 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>same i)
  have loc : Frame t v:=fun i _ _=>same i
  obtain ⟨mulReg,digitReg⟩:=b.regs u x₀ x₁ x₂
  obtain ⟨v',j,i,z,_,_⟩:=Mill.prepaid_run (s:=v) (x:=x) h mulReg digitReg e g
    (by unfold Mill.Holds;rw [eq];exact held)
  have run : Runs h (readStep l pack n) t v' 0 0 (c+10+6536) 0 0 :=
    (r.post (b.execute h u)).seq j
  exact ⟨v',run.adjust (by omega) rfl rfl,(f.trans loc).trans i,z⟩

theorem check (a : Checked l k) (b : Checked (pack.reserve n) m) :
    Checked (readStep l pack n) (k+m+34):=by
  obtain ⟨v,w⟩:=b
  rw [Pack.reserve,Emit.valid_append,Bool.and_eq_true] at v
  rw [Pack.reserve,List.length_append] at w
  have body : Checked pack.code m:=⟨v.2,by omega⟩
  exact (a.append body).append Mill.prepaid_checked

def bottomCore (bits : Nat) := many [li .x12 1,shl .x12 .x12 (BitVec.ofNat 6 bits),
  binary .REMU .x13 .x5 .x12]
def bottom := bottomCore 32
def middle := many [li .x12 1,shl .x12 .x12 32,shr .x13 .x5 32]
def upperPart (bits : Nat) := many [li .x12 1,shl .x12 .x12 (BitVec.ofNat 6 bits),
  binary .REMU .x13 .x6 .x12]

theorem middle_move (x : Nat) : Move middle 5 (w x) z₁ z₂ (2^32) (x/2^32%2^32):=by
  refine ⟨fun h st=>((middle).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 5≤11 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s r _ _
  have e : w 1 <<< (32:Nat)=w (2^32):=by rw [w_shl,Nat.one_mul]
  refine ⟨e,?_⟩
  change s.getReg .x5 >>> (32:Nat)=_
  rw [r,Unpack.shr_word]
  exact congrArg w (show (w x).toNat/2^32=x/2^32%2^32 from Nat.mod_mul_right_div_self x (2^32) (2^32))

theorem pow_lt (b : bits < 64) : 2^bits < (2:Nat)^64:=Nat.pow_lt_pow_right (by decide) b

theorem lo_mod (x : Nat) (b : bits < 64) : (w x).toNat%2^bits=x%2^bits:=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 b.le)

theorem upper_move (x : Nat) (b : bits < 64) :
    Move (upperPart bits) 8 z₀ (w x) z₂ (2^bits) (x%2^bits):=by
  refine ⟨fun h st=>((upperPart bits).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 8≤11 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ r _
  have e : w 1 <<< (BitVec.ofNat 6 bits).toNat=w (2^bits):=by
    rw [w_shl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.one_mul]
  refine ⟨e,?_⟩
  change rv64_remu (s.getReg .x6) (w 1 <<< (BitVec.ofNat 6 bits).toNat)=_
  rw [e,r,Upper.rem_word _ (Nat.two_pow_pos _) (pow_lt b),lo_mod x b]

theorem bottom_aux (x : Nat) (b : bits < 64) :
    Move (bottomCore bits) 8 (w x) z₁ z₂ (2^bits) (x%2^bits):=by
  refine ⟨fun h st=>((bottomCore bits).run h st ⟨trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 8≤11 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s r _ _
  have e : w 1 <<< (BitVec.ofNat 6 bits).toNat=w (2^bits):=by
    rw [w_shl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.one_mul]
  refine ⟨e,?_⟩
  change rv64_remu (s.getReg .x5) (w 1 <<< (BitVec.ofNat 6 bits).toNat)=_
  rw [e,r,Upper.rem_word _ (Nat.two_pow_pos _) (pow_lt b),lo_mod x b]

theorem bottom_move (x : Nat) : Move bottom 8 (w x) z₁ z₂ (2^32) (x%2^32):=
  bottom_aux x (by decide : 32<64)

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedPieces
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

theorem join_upper (a : Nat) (b : bits + k=64) :
    (w a).toNat / 2^bits + a / 2^64 * 2^k=a/2^bits:=by
  have e : 2^64=(2:Nat)^bits*2^k:=by rw [← Nat.pow_add,b]
  change a%2^64/2^bits+_=_
  rw [e,Nat.mod_mul_right_div_self,← Nat.div_div_eq_div_mul,
    Nat.mul_comm _ (2^k),Nat.mod_add_div]

/-- The first sweep appends bits 63 through 63+bits. The second
appends the remaining 63 bits, with a multiplier that fits in one word. -/
def wide (bits : Nat) := many [li .x12 1,shl .x12 .x12 (BitVec.ofNat 6 (bits+1)),
  shr .x14 .x5 63,shl .x15 .x6 1,binary .ADD .x14 .x14 .x15,
  binary .REMU .x13 .x14 .x12]

theorem wide_move (x : Nat) (b : bits+1<64) :
    Move (wide bits) 11 (w x) (w (x/2^64)) z₂ (2^(bits+1)) (x/2^63%2^(bits+1)):=by
  refine ⟨fun h st=>(wide bits).run h st
      ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ 2,fun _ _=>rfl,?_⟩
  intro s u v _
  have e : w 1 <<< (BitVec.ofNat 6 (bits+1)).toNat=w (2^(bits+1)):=by
    rw [w_shl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt b,Nat.one_mul]
  refine ⟨e,?_⟩
  change rv64_remu ((s.getReg .x5 >>> (63:Nat)) + (s.getReg .x6 <<< (1:Nat)))
    (w 1 <<< (BitVec.ofNat 6 (bits+1)).toNat)=_
  rw [e,u,v,Unpack.shr_word,w_shl,w_add,join_upper x (by decide : 63+1=64),
    Upper.rem_word _ (Nat.two_pow_pos _) (pow_lt b),lo_mod _ b]

def lowerCode (l : Code) (k : Nat) := readStep l (wide k) 11 ++ readStep l (bottomCore 63) 8
def lowerFee (c : Nat):=c+8+7228+(c+5+7228+(c+8+7228))

theorem lower_run (a : Read s l c (w x) (w (x/2^64)) z₂) (b : bits+1 < 64) :
    Action s (lowerCode l bits) (lowerFee c) (scale (x%2^(64+bits)) (2^(64+bits))):=by
  have first:=a.step (wide_move x b) (pow_lt b) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have last:=a.step (bottom_aux x (by decide : 63<64)) (by decide) (Nat.mod_lt _ (by decide))
  have r:=Mill.pair first last
  rw [← Nat.mod_mul,← Nat.pow_add,show 63+(bits+1)=64+bits by omega] at r
  exact r.relax (by unfold lowerFee;omega)

theorem check_low (a : Checked l k) (b : Checked ((wide bits).reserve 11) 11) :
    Checked (lowerCode l bits) (k+8+34+(k+8+34+(k+8+34))):=by
  have p : Checked ((bottomCore 63).reserve 8) 8:=by unfold Checked;decide +kernel
  exact ((check a b).append (check a p)).relax (by omega)

def saltCode:=lowerCode (direct 4104) 33
def chainCode (i : Nat):=lowerCode (linear output i) 57

theorem salt_run (a : Sources s salt draw result) :
    Action s saltCode (lowerFee 10) (scale salt.toFin.val (2^97)):=by
  have r:=lower_run (read_salt a) (bits:=33) (by decide)
  rw [Nat.mod_eq_of_lt (show salt.toNat<2^(64+33) from salt.isLt)] at r
  exact r

theorem chain_low (r : Salt) (d : Draw) (o : Openings) (i : Fin 131) :
    ((Wire.value r d o).chain i).lo.val=(Wire.chainNode o i.val).toNat%2^121:=by
  exact Nat.mod_mul_right_mod (Wire.chainNode o i.val).toNat (2^121) 176

theorem chain_run (a : Sources s salt draw result) (i : Fin 131) :
    Action s (chainCode i.val) (lowerFee 10)
      (scale ((Wire.value salt draw result).chain i).lo.val (2^121)):=by
  rw [chain_low]
  exact lower_run (chain a.toReady i.isLt) (bits:=57) (by decide)

theorem low_checked : Checked saltCode 174 ∧ ∀ i : Fin 131, Checked (chainCode i.val) 174:=
  ⟨check_low checked.2.2.1 (by unfold Checked;decide +kernel),
    fun i=>check_low (checked.2.2.2.2.1 i) (by unfold Checked;decide +kernel)⟩

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedHigh
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

theorem read_upper (x : Nat) (b : bits + k=64) (l : bits < 64) (r : k<64) :
    (w (x/2^64) >>> (BitVec.ofNat 6 bits).toNat) +
      (w (x/2^128) <<< (BitVec.ofNat 6 k).toNat)=w (x/2^(64+bits)):=by
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt r,
    Unpack.shr_word,w_shl,w_add]
  have eq : x/2^128=x/2^64/2^64:=by rw [Nat.div_div_eq_div_mul,← Nat.pow_add]
  rw [eq,join_upper _ b,Nat.div_div_eq_div_mul,← Nat.pow_add]

def high (bits k : Nat) := many [li .x12 176,shr .x14 .x6 (BitVec.ofNat 6 bits),
  shl .x15 .x7 (BitVec.ofNat 6 k),binary .ADD .x14 .x14 .x15,
  binary .REMU .x13 .x14 .x12]

theorem high_move (x : Nat) (b : bits + k=64) (l : bits < 64) (r : k<64)
    (e : x/2^(64+bits)<2^64) :
    Move (high bits k) 10 z₀ (w (x/2^64)) (w (x/2^128)) 176 (x/2^(64+bits)%176):=by
  refine ⟨fun h st=>((high bits k).run h st ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ 2).weaken
    (show 10≤11 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ u v
  refine ⟨rfl,?_⟩
  change rv64_remu ((s.getReg .x6 >>> (BitVec.ofNat 6 bits).toNat) +
    (s.getReg .x7 <<< (BitVec.ofNat 6 k).toNat)) (w 176)=_
  rw [u,v,read_upper _ b l r,remN e (by decide) (by decide)]

def chainHigh (i : Nat):=readStep (linear output i) (high 57 7) 10
def pathHigh (i : Nat):=readStep (linear Corridor.base i) (high 56 8) 10

theorem chain_hi (r : Salt) (d : Draw) (o : Openings) (i : Fin 131) :
    ((Wire.value r d o).chain i).hi.val=(Wire.chainNode o i.val).toNat/2^121%176:=
  Nat.mod_mul_right_div_self (Wire.chainNode o i.val).toNat (2^121) 176

theorem chain_high (a : Sources s salt draw result) (i : Fin 131) :
    Action s (chainHigh i.val) 7248
      (scale ((Wire.value salt draw result).chain i).hi.val 176):=by
  rw [chain_hi]
  have z : (Wire.chainNode result i.val).toNat < 2^129:=(Wire.chainNode result i.val).isLt
  have k:=chain a.toReady i.isLt
  unfold NodeAt at k
  exact k.step (high_move _ (by decide : 57+7=64) (by decide) (by decide) (by omega))
    (by decide) (Nat.mod_lt _ (by decide))

theorem path_high (a : Sources s salt draw result) (i : Fin 36) :
    Action s (pathHigh i.val) 7248
      (scale ((Wire.value salt draw result).matched i).val 176):=by
  have z : (Wire.pathNode result i.val).toNat < 2^129:=(Wire.pathNode result i.val).isLt
  have k:=path a.toReady i.isLt
  unfold NodeAt at k
  exact k.step (high_move _ (by decide : 56+8=64) (by decide) (by decide) (by omega))
    (by decide) (Nat.mod_lt _ (by decide))

theorem high_checked : (∀ i : Fin 131, Checked (chainHigh i.val) 60) ∧
    (∀ i : Fin 36, Checked (pathHigh i.val) 60):=by
  have t : Checked ((high 57 7).reserve 10) 10 ∧ Checked ((high 56 8).reserve 10) 10:=by
    unfold Checked;decide +kernel
  exact ⟨fun i=>check (checked.2.2.2.2.1 i) t.1,fun i=>check (checked.2.2.2.2.2 i) t.2⟩

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerFeedFold
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
namespace Feed

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

def descend (f : Nat → Code) : Nat → Code
  | 0=>[]
  | n+1=>f n++descend f n

theorem descend_head (f : Nat → Code) (n : Nat) :
    descend f (n+1)=descend (fun i=>f (i+1)) n++f 0:=by
  induction n with
  | zero=>simp only [descend,List.append_nil,List.nil_append]
  | succ m ih=>rw [descend,ih,← List.append_assoc];rfl

theorem fold_ok {f : Nat → Code} (a : ∀ i : Fin n, Checked (f i.val) k) :
    Checked (descend f n) (k*n):=by
  induction n with
  | zero=>exact ⟨rfl,by simp [descend]⟩
  | succ n ih=>
    rw [descend,Nat.mul_succ,Nat.add_comm]
    exact (a ⟨n,by omega⟩).append (ih (fun i=>a i.castSucc))

theorem fold (f : Nat → Code) (d : Fin n → Fin r)
    (a : ∀ i, Action s (f i.val) c (scale (d i).val r)) :
    Action s (descend f n) (c*n) (radixFold d):=by
  induction n generalizing f with
  | zero=>
    rw [Nat.mul_zero,descend]
    exact Mill.Action.idle
  | succ n ih=>
    rw [descend_head,Nat.mul_succ]
    have k:=ih (fun j=>f (j+1)) (fun j=>d j.succ) (fun j=>a j.succ)
    exact k.seq (a 0)

/-- A row is visited at its own address. The count is the number of
lower indices still to visit. Both cursor registers survive the sweeps. -/
def RowEffect (src : MachineState) (l : Code) (c p n : Nat) (f : Nat → Nat) : Prop :=
  ∀ (h : Hash) {s : MachineState} {x : Nat}, Frame src s → Mill.Holds s x →
    s.getReg .x24=w p → s.getReg .x25=w n →
    ∃ t, Exec h l s t c 0 0 ∧ Frame src t ∧ Mill.Holds t (f x) ∧
      t.getReg .x24=w p ∧ t.getReg .x25=w n

def rowDigit (g : Pack) := (ShortDebit.reserve loadThree 20 ++ g.code) ++ Mill.prepaidDigit

theorem row_digit (k : 2832≤p) (v : Cell s p nd)
    (b : Move pack a (w nd.toNat) (w (nd.toNat/2^64)) (w (nd.toNat/2^128)) mult cin)
    (keep : ∀ st : MachineState, (pack.next st).getReg .x24=st.getReg .x24 ∧
      (pack.next st).getReg .x25=st.getReg .x25)
    (fit : mult < 2^64) (bound : cin < mult) :
    RowEffect s (rowDigit pack) 6556 p n (scale cin mult):=by
  intro h t x frame held ptr left
  have lim:=v.before
  have heap : Heap.start≤2^24:=by decide
  obtain ⟨loadRun,mem,r₀,r₁,r₂⟩:=load_run h ptr ⟨k,by omega,v.words.aligned⟩
  have read : Runs h (ShortDebit.reserve loadThree 20) t (loadThree.next t) 0 11 20 0 0 :=
    ShortDebit.pay (x:=20) (r:=0) loadRun (by decide) (by decide)
  rw [frame p (by omega) (.inr k),v.words.lo,low,Dir.low,w_mod] at r₀
  rw [frame (p+8) (by omega) (.inr (by omega)),v.words.hi,highPart,Dir.high] at r₁
  rw [frame (p+16) (by omega) (.inr (by omega)),v.top] at r₂
  let u:=loadThree.next t
  let z:=pack.next u
  obtain ⟨fac,dig⟩:=b.regs u r₀ r₁ r₂
  have same (i : Nat) : rd z i=rd t i:=(b.keep u i).trans (mem i)
  have eq : Mill.words z 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>same i)
  have pre : Frame t z:=fun i _ _=>same i
  obtain ⟨out,run,loc,done,addr,count⟩:=Mill.prepaid_run (s:=z) (x:=x) h fac dig fit bound
    (by unfold Mill.Holds;rw [eq];exact held)
  have work : Runs h (rowDigit pack) t out 0 0 (20+6536) 0 0 :=
    (read.post (b.execute h u)).seq run
  exact ⟨out,work,(frame.trans pre).trans loc,done,
    (addr.trans (keep u).1).trans ptr,(count.trans (keep u).2).trans left⟩

theorem RowEffect.pair (hi : RowEffect s l c p k (scale x m))
    (lo : RowEffect s l' d p k (scale y n)) :
    RowEffect s (l++l') (c+d) p k (scale (y+n*x) (n*m)):=by
  intro h t z frame held ptr left
  obtain ⟨u,r,f,q,i,j⟩:=hi h frame held ptr left
  obtain ⟨v,r',f',q',i',j'⟩:=lo h f q i j
  refine ⟨v,r.pre r',f',?_,i',j'⟩
  have eq : scale y n (scale x m z)=scale (y+n*x) (n*m) z:=by
    simp only [scale,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [← eq]
  exact q'

def rowLow := rowDigit (wide 57) ++ rowDigit (bottomCore 63)
def rowHigh := rowDigit (high 57 7)
def rowMatch := rowDigit (high 56 8)

theorem row_low (a : Sources s salt draw result) (i : Fin 131) :
    RowEffect s rowLow 13112 (output+32*i.val) i.val
      (scale ((Wire.value salt draw result).chain i).lo.val (2^121)):=by
  rw [chain_low]
  let x:=(Wire.chainNode result i.val).toNat
  have v : Cell s (output+32*i.val) (Wire.chainNode result i.val):=
    a.chains i.val (by rw [a.count];exact i.isLt)
  have k : 2832≤output+32*i.val:=Nat.le_trans (by decide : 2832≤output) (Nat.le_add_right _ _)
  have hi:=row_digit (n:=i.val) k v (wide_move x (by decide : 57+1<64))
    (fun _=>⟨rfl,rfl⟩) (by decide) (Nat.mod_lt _ (by decide))
  have lo:=row_digit (n:=i.val) k v (bottom_aux x (by decide : 63<64))
    (fun _=>⟨rfl,rfl⟩) (by decide) (Nat.mod_lt _ (by decide))
  have both:=hi.pair lo
  rw [← Nat.mod_mul,← Nat.pow_add] at both
  exact both

theorem row_high (a : Sources s salt draw result) (i : Fin 131) :
    RowEffect s rowHigh 6556 (output+32*i.val) i.val
      (scale ((Wire.value salt draw result).chain i).hi.val 176):=by
  rw [chain_hi]
  have v : Cell s (output+32*i.val) (Wire.chainNode result i.val):=
    a.chains i.val (by rw [a.count];exact i.isLt)
  have k : 2832≤output+32*i.val:=Nat.le_trans (by decide : 2832≤output) (Nat.le_add_right _ _)
  have z : (Wire.chainNode result i.val).toNat < 2^129:=(Wire.chainNode result i.val).isLt
  exact row_digit k v (high_move (Wire.chainNode result i.val).toNat
    (by decide : 57+7=64) (by decide) (by decide) (by omega))
    (fun _=>⟨rfl,rfl⟩) (by decide) (Nat.mod_lt _ (by decide))

theorem row_match (a : Sources s salt draw result) (i : Fin 36) :
    RowEffect s rowMatch 6556 (Corridor.base+32*i.val) i.val
      (scale ((Wire.value salt draw result).matched i).val 176):=by
  have v : Cell s (Corridor.base+32*i.val) (Wire.pathNode result i.val):=
    a.siblings i.val (by rw [a.size];exact i.isLt)
  have k : 2832≤Corridor.base+32*i.val:=
    Nat.le_trans (by decide : 2832≤Corridor.base) (Nat.le_add_right _ _)
  have z : (Wire.pathNode result i.val).toNat < 2^129:=(Wire.pathNode result i.val).isLt
  exact row_digit k v (high_move (Wire.pathNode result i.val).toNat
    (by decide : 56+8=64) (by decide) (by decide) (by omega))
    (fun _=>⟨rfl,rfl⟩) (by decide) (Nat.mod_lt _ (by decide))

/-- The current highest digit enters the accumulator before the lower digits. -/
theorem radix_last (d : Fin (n+1) → Fin r) (x : Nat) :
    radixFold d x = radixFold (fun i : Fin n=>d i.castSucc)
      (scale (d (Fin.last n)).val r x):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (d 0).val+r*radixFold (fun i : Fin (n+1)=>d i.succ) x =
      (d 0).val+r*radixFold (fun i : Fin n=>d i.succ.castSucc)
        (scale (d (Fin.last (n+1))).val r x)
    rw [ih (fun i : Fin (n+1)=>d i.succ)] <;> rfl

def rowStart (p n : Nat) := many [li .x24 (p+32*n),li .x25 n]
def rowBack := many [immediate .ADDI .x24 .x24 (-32),immediate .ADDI .x25 .x25 (-1)]
def rowDone : Cond := ⟨.eq,.x25,.x0,by decide,by decide⟩
def rowBody (l : Code) := ShortDebit.reserve rowBack 6 ++ l
def rowLoop (l : Code) := untilTrue rowDone (rowBody l)
def rowTable (p n : Nat) (l : Code) := ShortDebit.reserve (rowStart p n) 5 ++ rowLoop l

theorem row_done (a : t.getReg .x25=w n) (b : n<2^64) : rowDone.read t=true ↔ n=0:=by
  change (t.getReg .x25 == w 0)=true ↔ _
  rw [a,beq_iff_eq,w_eq b (by decide)]

theorem row_next {f : Nat → Nat} (h : Hash)
    (step : RowEffect s l c (p+32*n) n f)
    (frame : Frame s t) (held : Mill.Holds t x)
    (ptr : t.getReg .x24=w (p+32*(n+1))) (left : t.getReg .x25=w (n+1)) :
    ∃ u, Runs h (rowBody l) t u 0 2 (6+c) 0 0 ∧ Frame s u ∧ Mill.Holds u (f x) ∧
      u.getReg .x24=w (p+32*n) ∧ u.getReg .x25=w n:=by
  have dec : Runs h (ShortDebit.reserve rowBack 6) t (rowBack.next t) 0 2 6 0 0 :=
    ShortDebit.run_reserve (a:=rowBack) (p:=0) (q:=2) (n:=6)
      h ⟨trivial,trivial,trivial⟩ (by decide) (by decide)
  have p' : (rowBack.next t).getReg .x24=w (p+32*n):=by
    change t.getReg .x24 + signExtend12 (-32)=_
    rw [ptr,Nat.mul_succ,← Nat.add_assoc,← w_add,BitVec.add_assoc,
      show w 32+signExtend12 (-32)=0#64 by decide,BitVec.add_zero]
  have n' : (rowBack.next t).getReg .x25=w n:=by
    change t.getReg .x25 + signExtend12 (-1)=_
    rw [left,Layout.dec_one _ (by omega),Nat.add_sub_cancel]
  have frame' : Frame s (rowBack.next t):=fun j a b=>frame j a b
  have held' : Mill.Holds (rowBack.next t) x:=by
    have same : Mill.words (rowBack.next t) 80 344=Mill.words t 80 344:=
      Mill.words_copy (fun _ _ _=>rfl)
    unfold Mill.Holds;rw [same];exact held
  obtain ⟨u,run,fr,v,a,b⟩:=step h frame' held' p' n'
  exact ⟨u,dec.seq (run.runs 2),fr,v,a,b⟩

theorem row_loop (h : Hash) (d : Fin (n+1) → Fin r)
    (rows : ∀ i : Fin (n+1), RowEffect s l c (p+32*i.val) i.val (scale (d i).val r))
    (small : (rowBody l).length+1 ≤ 2^18) (lim : n+1<2^64)
    (frame : Frame s t) (held : Mill.Holds t x)
    (ptr : t.getReg .x24=w (p+32*(n+1))) (left : t.getReg .x25=w (n+1)) :
    ∃ u, Exec h (rowLoop l) t u ((6+c)*(n+1)) 0 0 ∧ Frame s u ∧
      Mill.Holds u (radixFold d x):=by
  induction n generalizing t x with
  | zero=>
    obtain ⟨u,wk,fr,v,_,b⟩:=row_next (p:=p) (n:=0) h (rows (Fin.last 0)) frame held ptr left
    have run : Runs h (rowBody l) t u 0 1 (6+c) 0 0:=wk.weaken le_rfl (by decide) le_rfl
    rw [Nat.mul_one,radix_last]
    exact ⟨u,until_done (f:=rowDone) (q:=0) run ((row_done b (by decide)).mpr rfl),fr,v⟩
  | succ n ih=>
    obtain ⟨u,wk,fr,v,a,b⟩:=row_next (p:=p) (n:=n+1) h (rows (Fin.last (n+1))) frame held ptr left
    have more:=Bool.eq_false_iff.mpr (mt (row_done b (by omega)).mp (by omega))
    obtain ⟨z,rest,out,done⟩:=ih (fun i=>d i.castSucc) (fun i=>rows i.castSucc)
      (by omega) fr v a b
    have run : Exec h (rowLoop l) t z (6+c+(6+c)*(n+1)) 0 0 :=
      until_more (q:=0) (l:=rowBody l) (f:=rowDone) small wk more rest
    rw [radix_last,Nat.mul_succ (6+c) (n+1),Nat.add_comm ((6+c)*(n+1))]
    exact ⟨z,run,out,done⟩

def RowInit (p n : Nat) : Prop :=
  (rowStart p n).cost=3 ∧ ∀ t : MachineState, (rowStart p n).ok t ∧
    ((rowStart p n).next t).getReg .x24=w (p+32*n) ∧
    ((rowStart p n).next t).getReg .x25=w n ∧
    ∀ i, rd ((rowStart p n).next t) i=rd t i

theorem row_table (d : Fin (n+1) → Fin r)
    (rows : ∀ i : Fin (n+1), RowEffect s l c (p+32*i.val) i.val (scale (d i).val r))
    (start : RowInit p (n+1)) (small : (rowBody l).length+1 ≤ 2^18)
    (lim : n+1<2^64) (bill : 5+(6+c)*(n+1) ≤ b) :
    Action s (rowTable p (n+1) l) b (radixFold d):=by
  intro h t x frame held
  obtain ⟨ok,ptr,left,mem⟩:=start.2 t
  let u:=(rowStart p (n+1)).next t
  have first : Exec h (ShortDebit.reserve (rowStart p (n+1)) 5) t u 5 0 0 :=
    ShortDebit.run_reserve (a:=rowStart p (n+1)) (p:=0) (q:=0) (n:=5)
      h ok (by decide) (by rw [start.1])
  have fr : Frame s u:=frame.trans (fun i _ _=>mem i)
  have eq : Mill.words u 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>mem i)
  have v : Mill.Holds u x:=by unfold Mill.Holds;rw [eq];exact held
  obtain ⟨z,run,f,q⟩:=row_loop h d rows small lim fr v ptr left
  exact ⟨z,(first.pre run).relax bill,f,q⟩

def chains:=rowTable output 131 rowLow
def tops:=rowTable output 131 rowHigh
def matchesCode:=rowTable Corridor.base 36 rowMatch

theorem chain_start : RowInit output 131:=
  ⟨rfl,fun _=>⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,rfl,rfl,fun _=>rfl⟩⟩
theorem match_start : RowInit Corridor.base 36:=
  ⟨rfl,fun _=>⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,rfl,rfl,fun _=>rfl⟩⟩

theorem fold_run (a : Sources s salt draw result) :
    let v:=Wire.value salt draw result
    Action s chains (lowerFee 10*131) (radixFold (fun i=>(v.chain i).lo)) ∧
    Action s tops (7248*131) (radixFold (fun i=>(v.chain i).hi)) ∧
    Action s matchesCode (7248*36) (radixFold v.matched) :=by
  let v:=Wire.value salt draw result
  exact ⟨row_table (n:=130) (p:=output) (l:=rowLow) (c:=13112) (b:=lowerFee 10*131)
      (fun i=>(v.chain i).lo) (row_low a) chain_start (by decide +kernel) (by decide) (by decide),
    row_table (n:=130) (p:=output) (l:=rowHigh) (c:=6556) (b:=7248*131)
      (fun i=>(v.chain i).hi) (row_high a) chain_start (by decide +kernel) (by decide) (by decide),
    row_table (n:=35) (p:=Corridor.base) (l:=rowMatch) (c:=6556) (b:=7248*36)
      v.matched (row_match a) match_start (by decide +kernel) (by decide) (by decide)⟩

theorem sizes : Checked chains 22794 ∧ Checked tops 7860 ∧ Checked matchesCode 2160:=by
  unfold Checked;decide +kernel

end Feed

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSpoolIndex
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources descend)
open A156.Flow (f1 f3)
open R1R2.Wire (offset)
namespace Spool

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits shift : Nat} {pack : Pack}

variable {flags : Position} {idx : Fin 36}

def loc (a b : Route156.Flag) := a.val*2^3 + b.val*2^2
def tabulate := many [li .x18 959,binary .SLTU .x19 .x18 .x5,li .x18 311,
  binary .SLTU .x20 .x18 .x7,shl .x19 .x19 3,shl .x20 .x20 2,
  binary .ADD .x21 .x19 .x20]

theorem bit (e : x<2^64) (b : y < 2^64) :
    (if BitVec.ult (w y) (w x) then (1:Word) else 0)=
      w (if x<y+1 then 0 else 1):=by
  simp only [w_ult b e,decide_eq_true_eq];split_ifs <;> first | omega | rfl

theorem reg (a : Passage.Fields s p₀) :
    (tabulate.next s).getReg .x21=w (loc (f1 p₀) (f3 p₀)):=by
  have b:=p₀.f1.isLt
  have k:=p₀.f3.isLt
  have t : (tabulate.next s).getReg .x21 = (((if BitVec.ult (w 959) (s.getReg .x5) then (1:Word) else 0) <<< (3:Nat)) + ((if BitVec.ult (w 311) (s.getReg .x7) then (1:Word) else 0) <<< (2:Nat))):=rfl
  rw [t,a.f1,a.f3,bit (by omega) (by decide),bit (by omega) (by decide),
    w_shl,w_shl,w_add]
  have f : (f1 p₀).val=(if p₀.f1.val<959+1 then 0 else 1):=by
    unfold f1;split_ifs <;> first | rfl | omega
  have u : (f3 p₀).val=(if p₀.f3.val<311+1 then 0 else 1):=by
    unfold f3;split_ifs <;> first | rfl | omega
  rw [loc,f,u]

/-- A pair holds all four flag cases for two neighbouring path records.
The low 32 bits of x22 start at the final pair. Each earlier boundary
conditionally adds the difference from the pair on its right. -/
def lastPair : Nat := 0x88887777
def difference : Nat → Nat
  | 0 => 0xbcd4b779
  | 1 => 0x576fd557
  | 2 => 0xfbbf6ffc
  | 3 => 0xeeedbeef
  | 4 => 0xdde2edde
  | 5 => 0x376ee337
  | 6 => 0x0ce170ee
  | 7 => 0xddddce0e
  | 8 => 0xddddddde
  | 9 => 0x3736e2e3
  | 10 => 0xeced6f6f
  | 11 => 0xfdfdcfd0
  | 12 => 0xddddddde
  | 13 => 0x3736e2e3
  | 14 => 0xebec6f6f
  | 15 => 0xddddbfc0
  | 16 => 0xddddcccd
  | _ => 0

def hiPart (v : Nat) := BitVec.ofNat 20 ((v+2048)/4096)
def loPart (v : Nat) := BitVec.ofNat 12 v
def wordPair (v : Nat) : Word :=
  ((hiPart v).zeroExtend 32 <<< (12:Nat) : BitVec 32).signExtend 64 + signExtend12 (loPart v)

def pairLoad (dst : Reg) (v : Nat) (hd : dst ≠ .x31 := by decide) :=
  (Pack.high dst (hiPart v) hd).seq (immediate .ADDI dst dst (loPart v) hd hd)

def cutAt (k : Nat) := BitVec.ofNat 12 (2*(k+1))
def addPair (k : Nat) := many [
  pairLoad .x20 (difference k),immediate .SLTIU .x19 .x25 (cutAt k),
  binary .MUL .x20 .x20 .x19,binary .ADD .x22 .x22 .x20]

def pairSteps : Nat → Pack
  | 0 => pairLoad .x22 lastPair
  | k+1 => (pairSteps k).seq (addPair k)

def correction (j : Word) (k : Nat) : Word :=
  wordPair (difference k) * (if j.ult (signExtend12 (cutAt k)) then 1 else 0)

def pairSum (j : Word) : Nat → Word
  | 0 => wordPair lastPair
  | k+1 => pairSum j k + correction j k

theorem pair_steps (k : Nat) (s : MachineState) :
    let t:=(pairSteps k).next s
    (pairSteps k).ok s ∧ t.getReg .x22=pairSum (s.getReg .x25) k ∧
      t.getReg .x21=s.getReg .x21 ∧ t.getReg .x24=s.getReg .x24 ∧
      t.getReg .x25=s.getReg .x25 ∧ ∀ j,rd t j=rd s j:=by
  induction k with
  | zero=>exact ⟨⟨trivial,trivial⟩,rfl,rfl,rfl,rfl,fun _=>rfl⟩
  | succ k ih=>
    let u:=(pairSteps k).next s
    obtain ⟨ok,total,rest⟩:=ih
    refine ⟨⟨ok,⟨⟨trivial,trivial⟩,trivial,trivial,trivial,trivial⟩⟩,?_,rest⟩
    change u.getReg .x22 + correction (u.getReg .x25) k=_
    exact congrArg₂ (fun v j : Word=>v + correction j k) total rest.2.2.1

def chooseNibble := many [
  shl .x23 .x25 4,immediate .ANDI .x23 .x23 16,binary .SRL .x22 .x22 .x23,
  binary .SRL .x22 .x22 .x21,immediate .ANDI .x21 .x22 15]

def nibble (v j a : Word) : Word :=
  let shift:=((j <<< (4:Nat)) &&& signExtend12 16).toNat%64
  ((v >>> shift) >>> (a.toNat%64)) &&& signExtend12 15

/- Exhaustive check of the 36 rows and four flag combinations against
the scheme's width schedule, including signed LUI and ADDI behaviour. -/
set_option maxHeartbeats 4000000 in
theorem nibble_ok : ∀ i : Fin 36, ∀ a b : Route156.Flag,
    nibble (pairSum (w i.val) 17) (w i.val) (w (loc a b)) =
      w (Route156.matched a b i.val):=by decide +kernel

def readFlags := many [li .x3 335872,fetch .x5 .x3 96,fetch .x7 .x3 112]
def routeIndex := ((readFlags.seq tabulate).seq (pairSteps 17)).seq chooseNibble
def indexCode := ShortDebit.reserve routeIndex 167

theorem staged (a b c d : Pack) (s : MachineState) :
    (((a.seq b).seq c).seq d).next s=d.next (c.next (b.next (a.next s))) := rfl

theorem staged_ok {a b c d : Pack} {s : MachineState} (x : a.ok s) (y : b.ok (a.next s))
    (z : c.ok (b.next (a.next s))) (v : d.ok (c.next (b.next (a.next s)))) :
    (((a.seq b).seq c).seq d).ok s := ⟨⟨⟨x,y⟩,z⟩,v⟩

theorem choose_steps (t : MachineState) :
    chooseNibble.ok t ∧ (∀ j,rd (chooseNibble.next t) j=rd t j) ∧
      (chooseNibble.next t).getReg .x21=nibble (t.getReg .x22) (t.getReg .x25) (t.getReg .x21) ∧
      (chooseNibble.next t).getReg .x24=t.getReg .x24 ∧
      (chooseNibble.next t).getReg .x25=t.getReg .x25 :=
  ⟨⟨trivial,trivial,trivial,trivial,trivial,trivial⟩,fun _=>rfl,rfl,rfl,rfl⟩

/-- The flag word depends only on the two loaded coordinates. -/
theorem tab_congr {u v : MachineState} (a : u.getReg .x5=v.getReg .x5)
    (b : u.getReg .x7=v.getReg .x7) :
    (tabulate.next u).getReg .x21=(tabulate.next v).getReg .x21 := by
  have e (s : MachineState) : (tabulate.next s).getReg .x21 =
      (((if BitVec.ult (w 959) (s.getReg .x5) then (1:Word) else 0) <<< (3:Nat)) +
        ((if BitVec.ult (w 311) (s.getReg .x7) then (1:Word) else 0) <<< (2:Nat))) := rfl
  rw [e,e,a,b]

theorem flag_steps (a : LoadedAt s draw) (h : Hash) :
    readFlags.ok s ∧ (tabulate.next (readFlags.next s)).getReg .x21=
        w (loc (f1 draw.pos) (f3 draw.pos)) ∧
      (tabulate.next (readFlags.next s)).getReg .x24=s.getReg .x24 ∧
      (tabulate.next (readFlags.next s)).getReg .x25=s.getReg .x25 ∧
      ∀ j,rd (tabulate.next (readFlags.next s)) j=rd s j := by
  refine ⟨?_,?_,rfl,rfl,fun _=>rfl⟩
  · change True ∧ accessValid (w 335872+w 96) 8 = true ∧
      accessValid (w 335872+w 112) 8 = true ∧ True
    decide
  · have f := (Passage.fields_run h a).2
    exact (tab_congr (u:=readFlags.next s) (v:=Passage.readFields.next s) rfl rfl).trans (reg f)

theorem index_run (a : LoadedAt s draw) (h : Hash) (i : Fin 36)
    (count : s.getReg .x25=w i.val) :
    ∃ t, Runs h indexCode s t 0 12 167 0 0 ∧ (∀ j,rd t j=rd s j) ∧
      t.getReg .x21=w (Wire.b draw.pos i.val) ∧
      t.getReg .x24=s.getReg .x24 ∧ t.getReg .x25=s.getReg .x25:=by
  obtain ⟨loads,sel,ptr₀,left₀,mem₀⟩:=flag_steps a h
  obtain ⟨ready,total,whereAt,ptr,left,mem⟩:=pair_steps 17 (tabulate.next (readFlags.next s))
  obtain ⟨fin,memEnd,val,ptrEnd,leftEnd⟩:=
    choose_steps ((pairSteps 17).next (tabulate.next (readFlags.next s)))
  have ok : routeIndex.ok s := staged_ok loads
    ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ ready fin
  have run : Runs h indexCode s (routeIndex.next s) 0 12 167 0 0 :=
    ShortDebit.run_reserve (a:=routeIndex) (p:=0) (q:=12) (n:=167)
      h ok (by decide) (by decide +kernel)
  have eq : routeIndex.next s=chooseNibble.next
      ((pairSteps 17).next (tabulate.next (readFlags.next s))) :=
    staged readFlags tabulate (pairSteps 17) chooseNibble s
  rw [eq] at run
  have num := left₀.trans count
  refine ⟨_,run,fun j=>(memEnd j).trans ((mem j).trans (mem₀ j)),?_,
    ptrEnd.trans (ptr.trans ptr₀),leftEnd.trans (left.trans left₀)⟩
  rw [val,total,whereAt,left,num,sel]
  exact nibble_ok i (f1 draw.pos) (f3 draw.pos)

end Spool

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSpoolAll
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources descend)
open A156.Flow (f1 f3)
open R1R2.Wire (offset)
namespace Spool

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits shift : Nat} {pack : Pack}

variable {flags : Position} {idx : Fin 36}

def trim := many [fetch .x14 .x24 0,li .x15 1,
  li .x18 63,binary .SUB .x18 .x18 .x21,binary .SLL .x12 .x15 .x18,
  binary .SRL .x17 .x14 .x21,binary .REMU .x13 .x17 .x12]

def headCode := (indexCode ++ trim.code) ++ Mill.prepaidDigit

theorem trim_result (x : Nat) (b : bits ≤ 9) :
    let m:=w 1 <<< ((w 63-w bits).toNat%64)
    m=w (2^(63-bits)) ∧
    rv64_remu (w x >>> ((w bits).toNat%64)) m=w (x%2^63/2^bits):=by
  have d : w 1 <<< ((w 63-w bits).toNat%64)=w (2^(63-bits)):=by
    rw [Ranker.low_sub (by omega),w_nat (by omega),Nat.mod_eq_of_lt (by omega),w_shl,Nat.one_mul]
  refine ⟨d,?_⟩
  rw [d,w_nat (by omega),Nat.mod_eq_of_lt (by omega),Unpack.shr_word,
    remN (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (w x).isLt) (Nat.two_pow_pos _)
      (Feed.pow_lt (by omega)),← Nat.mod_mul_right_div_self,
    ← Nat.pow_add,show bits+(63-bits)=63 by omega,Feed.lo_mod x (by decide)]

theorem take_head (h : Hash) (r : s.getReg .x21=w bits) (b : bits ≤ 9)
    (ptr : s.getReg .x24=w p) (e : rd s p=w x) (k : p<2^22) (y : p%8=0) :
    let t:=trim.next s
    Runs h trim.code s t 12 2 0 0 0 ∧ (∀ i,rd t i=rd s i) ∧
    t.getReg .x12=w (2^(63-bits)) ∧ t.getReg .x13=w (x%2^63/2^bits):=by
  have ok : trim.ok s:=by
    change accessValid (s.getReg .x24 + w 0) 8 = true ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
    rw [ptr,w_add,Nat.add_zero]
    exact ⟨access (by omega) y,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  have v : (trim.next s).getReg .x12 = (w 1 <<< ((w 63 - s.getReg .x21).toNat%64)) ∧
    (trim.next s).getReg .x13 = rv64_remu
      (s.getMem (s.getReg .x24 + w 0) >>> ((s.getReg .x21).toNat%64))
      (w 1 <<< ((w 63 - s.getReg .x21).toNat%64)):=⟨rfl,rfl⟩
  rw [r,ptr,w_add p,Nat.add_zero,as_rd,e] at v
  obtain ⟨u,j⟩:=trim_result x b
  exact ⟨trim.run h s ok 2,fun _=>rfl,v.1.trans u,v.2.trans j⟩

theorem head_run (a : Sources s salt draw result) (i : Fin 36) :
    let b:=Wire.b draw.pos i.val
    Feed.RowEffect s headCode 6703 (Corridor.base+32*i.val) i.val
      (scale ((Wire.pathNode result i.val).toNat%2^63/2^b) (2^(63-b))):=by
  have lim:=Wire.matched_le draw.pos i.isLt
  have g : Corridor.base=319616:=rfl
  have f:=i.isLt
  have cell : Cell s (Corridor.base+32*i.val) (Wire.pathNode result i.val) :=
    a.siblings i.val (by rw [a.size];exact i.isLt)
  have z:=cell.words.lo
  rw [low,Dir.low,Feed.w_mod] at z
  have bound : (Wire.pathNode result i.val).toNat%2^63 / 2^Wire.b draw.pos i.val <
      2^(63-Wire.b draw.pos i.val):=by
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  dsimp only
  intro h t x frame held ptr left
  obtain ⟨u,r,m,e,baseReg,count⟩:=index_run (Feed.change_fields a.fields frame) h i left
  have p:=((m _).trans (frame (Corridor.base+32*i.val) (by omega) (by omega))).trans z
  obtain ⟨q,mem,fac,dig⟩:=take_head h e lim (baseReg.trans ptr) p (by omega) (by omega)
  have same (j : Nat) : rd (trim.next u) j=rd t j:=(mem j).trans (m j)
  have eq : Mill.words (trim.next u) 80 344=Mill.words t 80 344:=Mill.words_copy (fun j _ _=>same j)
  have pre : Frame t (trim.next u):=fun j _ _=>same j
  obtain ⟨out,run,loc,done,addr,n⟩:=Mill.prepaid_run (s:=trim.next u) (x:=x) h fac dig
    (Feed.pow_lt (by omega)) bound (by unfold Mill.Holds;rw [eq];exact held)
  exact ⟨out,(r.post q).seq run,(frame.trans pre).trans loc,done,
    addr.trans (baseReg.trans ptr),n.trans (count.trans left)⟩

def portion:=Feed.rowDigit (Feed.wide 56) ++ headCode

theorem joint (x : Nat) (e : bits ≤ 9) :
    x%2^63/2^bits+2^(63-bits)*(x/2^63%2^57)=x%2^120/2^bits:=by
  have f : 2^63=(2:Nat)^bits*2^(63-bits):=by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have h : 2^120=(2:Nat)^63*2^57:=by rw [← Nat.pow_add]
  rw [h,Nat.mod_mul]
  conv => rhs;lhs;rhs;lhs; rw [f]
  rw [Nat.mul_assoc (2^bits),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]

theorem portion_run (a : Sources s salt draw result) (i : Fin 36) :
    Feed.RowEffect s portion 13259 (Corridor.base+32*i.val) i.val
      (scale (Wire.middle draw.pos result i.val) (2^Wire.width draw.pos i.val)):=by
  have b:=Wire.matched_le draw.pos i.isLt
  have v : Cell s (Corridor.base+32*i.val) (Wire.pathNode result i.val):=
    a.siblings i.val (by rw [a.size];exact i.isLt)
  have k : 2832≤Corridor.base+32*i.val:=
    Nat.le_trans (by decide : 2832≤Corridor.base) (Nat.le_add_right _ _)
  let n:=(Wire.pathNode result i.val).toNat
  have upper : Feed.RowEffect s (Feed.rowDigit (Feed.wide 56)) 6556
      (Corridor.base+32*i.val) i.val (scale (n/2^63%2^57) (2^57)) :=
    Feed.row_digit (n:=i.val) k v (Feed.wide_move n (by decide : 56+1<64))
      (fun _=>⟨rfl,rfl⟩) (by decide) (Nat.mod_lt _ (by decide))
  have r:=Feed.RowEffect.pair upper (head_run a i)
  have x : 63-Wire.b draw.pos i.val+57=Wire.width draw.pos i.val:=by
    change _=120-Wire.b draw.pos i.val
    omega
  rw [joint n b,← Nat.pow_add,x] at r
  exact r

/-- The order of accumulation is high record first. -/
def collected (d : Position) (o : Openings) (j : Nat) :=
  scale (Wire.chunks (Wire.width d) (Wire.middle d o) j) (2^offset (Wire.width d) j)

theorem collect_succ (d : Position) (o : Openings) (j v : Nat) :
    collected d o (j+1) v =
      collected d o j (scale (Wire.middle d o j) (2^Wire.width d j) v):=by
  unfold collected
  rw [Wire.chunks,offset,Nat.pow_add]
  simp only [scale,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem short : (Feed.rowBody portion).length+1≤2^18:=by decide +kernel

theorem collect (a : Sources s salt draw result) (h : Hash) (b : n+1≤36)
    (frame : Frame s t) (held : Mill.Holds t x)
    (ptr : t.getReg .x24=w (Corridor.base+32*(n+1))) (left : t.getReg .x25=w (n+1)) :
    ∃ u, Exec h (Feed.rowLoop portion) t u (13265*(n+1)) 0 0 ∧ Frame s u ∧
      Mill.Holds u (collected draw.pos result (n+1) x):=by
  induction n generalizing t x with
  | zero=>
    obtain ⟨u,wk,fr,v,_,z⟩:=Feed.row_next (p:=Corridor.base) (n:=0) h
      (portion_run a ⟨0,b⟩) frame held ptr left
    have run : Runs h (Feed.rowBody portion) t u 0 1 13265 0 0:=wk.weaken le_rfl (by decide) le_rfl
    refine ⟨u,until_done (f:=Feed.rowDone) (q:=0) run
      ((Feed.row_done z (by decide)).mpr rfl),fr,?_⟩
    rw [collect_succ]
    have empty (y : Nat) : collected draw.pos result 0 y=y:=by
      simp [collected,scale,Wire.chunks,offset]
    rw [empty]
    exact v
  | succ n ih=>
    obtain ⟨u,wk,fr,v,p,z⟩:=Feed.row_next (p:=Corridor.base) (n:=n+1) h
      (portion_run a ⟨n+1,b⟩) frame held ptr left
    have more:=Bool.eq_false_iff.mpr (mt (Feed.row_done z (by omega)).mp (by omega))
    obtain ⟨out,rest,frame',done⟩:=ih (by omega) fr v p z
    have run : Exec h (Feed.rowLoop portion) t out (13265+13265*(n+1)) 0 0 :=
      until_more (q:=0) (l:=Feed.rowBody portion) (f:=Feed.rowDone) short wk more rest
    rw [collect_succ,Nat.mul_succ 13265 (n+1),Nat.add_comm (13265*(n+1))]
    exact ⟨out,run,frame',done⟩

def stream := Feed.rowTable Corridor.base 36 portion

theorem run (a : Sources s salt draw result) :
    Action s stream (21768*36)
      (scale (Wire.value salt draw result).stream.toNat (2^4171)):=by
  intro h t x frame held
  obtain ⟨ok,ptr,left,mem⟩:=Feed.match_start.2 t
  let u:=(Feed.rowStart Corridor.base 36).next t
  have first : Exec h (ShortDebit.reserve (Feed.rowStart Corridor.base 36) 5) t u 5 0 0 :=
    ShortDebit.run_reserve (a:=Feed.rowStart Corridor.base 36) (p:=0) (q:=0) (n:=5)
      h ok (by decide) (by decide)
  have fr : Frame s u:=frame.trans (fun i _ _=>mem i)
  have eq : Mill.words u 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>mem i)
  have v : Mill.Holds u x:=by unfold Mill.Holds;rw [eq];exact held
  obtain ⟨z,work,f,q⟩:=collect (n:=35) a h (by decide) fr v ptr left
  have e : offset (Wire.width draw.pos) 36=4171:=
    (Route156.shape (f1 draw.pos) (f3 draw.pos)).2.1
  change Mill.Holds z (collected draw.pos result 36 x) at q
  unfold collected at q
  rw [← Wire.stream_nat,e] at q
  exact ⟨z,(first.pre work).relax (by decide),f,q⟩

theorem checked : Checked stream 7776:=by unfold Checked;decide +kernel

end Spool

end A156.Sign

end

-- ShrincsGolfCandidate.SignerSliceAll
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Ladder (baseTag Room Recorded)
open Compress (Packet)
open Bough (Point Valid Fixed Answered Component)
open Writer (pad span beginAt loc Zone Touch Produced Operation)
open Bough (Plan)
open A156.Sampling (Draw leaf bit owners arity)
open Grove (capture Traced Paired histories pairs Links)
open Bough (Trace)
open ForestLayer (ringBase subBase pathBase pathAt pathEnd metaBase metaAt metaEnd heightOf desired index direction ring root plan mix Meta inputCount outCount baseAt afterAt enabled)
open A156.Sampling (guard)
open Cascade (params paramsEnd Board literal)
open A156.Frozen (Terminal)
open Writer (Space)
open A156.Sampling (readDraw fields v1 v3 pick ownerIdx sh who position slot_bounds)
open A156.Digest (B₁ B₂ B₃)
open A156.ScanRefine (ansW0 ansW1 ansW2 ansW3 rvY rvLeaf)
open A156.VerifyWalk.Paths (pos0_ok pos2_ok low_owner route_ok)
open Scan (DigestWords)
open Unpack (LoadedAt divN remN)
open A156.VerifyWalk.Ranks (foldDigits fold_spec fold_lt root_len last_len triple_len Short)
open Setup (Table twin twin_low twin_high)
open Alphabet (output)
open Archive (Same)
open Passage (Stable completeBook goalAt)
open Canopy (depth)
open Orchard (cache nodeAt Cache)
open Passage (library)
open HT (basisFor saved preRow atRow tableTop accepted)
open Corridor (firstPtr limitPtr nonceAt openAt)
open Reveal (beginAtLayer endAtLayer)
open Turn (Checked Env Need Pending Outcome Win Built Inputs Prepared)
open Route (Mates)
open Dispatch (Bundle Stamp)
open Turn (pieces chainStart chainStop Untouched)
open A156.Codec (CodecValue Slot)
open A156.CodecMachine (expectedRank radixFold trailerFold)
open Mill (Frame Action scale Prepare)
open A156.ScanRefine (saltLo saltHi)
open Compress (low highPart)
open Feed (Sources Read NodeAt)
namespace Slice

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def half := 2^32
def hiWord (x : Nat):=x/2^64
def first (x den : Nat):=(hiWord x%den)*half+(x/half%half)
def second (x den : Nat):=(first x den%den)*half+(x%half)

theorem divide_more (x y : Nat) (g : 0 < den) :
    (x*half+y) / den = (x/den)*half+((x%den)*half+y)/den ∧
    (x*half+y) % den = ((x%den)*half+y)%den:=by
  have e : x*half+y=((x%den)*half+y)+den*(x/den*half):=by
    rw [← Nat.mul_assoc,Nat.add_right_comm,← Nat.add_mul,Nat.mod_add_div]
  rw [e,Nat.add_mul_div_left _ _ g,Nat.add_mul_mod_self_left,Nat.add_comm _ (x/den*half)]
  exact ⟨rfl,rfl⟩

theorem quotient (x : Nat) (g : 0 < den) :
    (first x den/den*half+second x den/den)=(x/den)%2^64:=by
  have eq (z : Nat) : z=z/half*half+z%half:=(Nat.div_add_mod' ..).symm
  have q : x/half=hiWord x*half+x/half%half:=by
    have a:=eq (x/half)
    rw [Nat.div_div_eq_div_mul] at a
    exact a
  have e : x=(hiWord x*half+x/half%half)*half+x%half:=by
    rw [← q];exact eq x
  have mid:=divide_more (hiWord x) (x/half%half) g
  have y:=divide_more (hiWord x*half+x/half%half) (x%half) g
  rw [mid.1,mid.2,← e,Nat.add_mul,Nat.add_assoc, Nat.mul_assoc _ half half] at y
  have bound : ∀ a b : Nat, b < half → (a%den*half+b)/den < half:=by
    intro a b k
    apply Nat.div_lt_of_lt_mul
    have v:=Nat.mul_le_mul_right half (Nat.mod_lt a g)
    rw [Nat.succ_mul] at v
    omega
  have b : first x den/den < half :=
    bound (hiWord x) _ (Nat.mod_lt _ (by unfold half;decide))
  have k : second x den/den < half :=
    bound (first x den) _ (Nat.mod_lt _ (by unfold half;decide))
  have d : first x den/den*half+second x den/den < half*half:=by
    have f:=Nat.mul_le_mul_right half b
    rw [Nat.succ_mul] at f
    omega
  change _=x/den%(half*half)
  rw [y.1,Nat.add_comm (_ * (half*half)) _,Nat.add_mul_mod_self_right]
  exact (Nat.mod_eq_of_lt d).symm

theorem limits (x : Nat) (g : den < 2^32) (p : 0<den) :
    first x den<2^64 ∧ second x den<2^64:=by
  have b (z w : Nat) : z%den*half+w%half<2^64:=by
    have e:=Nat.mod_lt z p
    have k:=Nat.mod_lt w (by decide : 0<2^32)
    unfold half;omega
  exact ⟨b _ _,b _ _⟩

theorem split32 (x : Nat) :
    w x >>> (32:Nat)=w (x/half%half) ∧
    w x-((w x >>> (32:Nat)) <<< (32:Nat))=w (x%half):=by
  have e : (w x).toNat/2^32=x/half%half:=Nat.mod_mul_right_div_self x half half
  rw [Unpack.shr_word,e,w_shl,← Feed.w_mod x]
  constructor
  · rfl
  · have b : x/half%half*2^32 ≤ x%2^64:=by
      have k:=Nat.div_mul_le_self (x%2^64) (2^32)
      change (x%2^64)/2^32=x/half%half at e
      rwa [e] at k
    rw [Ranker.low_sub b]
    exact congrArg w (by unfold half;omega)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def divide := many [shr .x15 .x5 32,shl .x14 .x15 32,binary .SUB .x5 .x5 .x14,
  binary .REMU .x16 .x6 .x9,binary .DIVU .x6 .x6 .x9,shl .x16 .x16 32,
  binary .ADD .x15 .x16 .x15,binary .DIVU .x17 .x15 .x9,binary .REMU .x18 .x15 .x9,
  shl .x18 .x18 32,binary .ADD .x18 .x18 .x5,binary .DIVU .x5 .x18 .x9,
  shl .x17 .x17 32,binary .ADD .x5 .x17 .x5]

theorem divide_regs (s : MachineState) :
    (divide.next s).getReg .x5 = (((rv64_divu ((((rv64_remu (s.getReg .x6) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 >>> (32:Nat)))) (s.getReg .x9)) <<< (32:Nat)) + (rv64_divu ((((rv64_remu ((((rv64_remu (s.getReg .x6) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 >>> (32:Nat)))) (s.getReg .x9)) <<< (32:Nat)) + (s.getReg .x5 - ((s.getReg .x5 >>> (32:Nat)) <<< (32:Nat))))) (s.getReg .x9))) ∧
    (divide.next s).getReg .x6 = (rv64_divu (s.getReg .x6) (s.getReg .x9)) ∧
    (divide.next s).getReg .x7 = s.getReg .x7 :=
  ⟨rfl,rfl,rfl⟩

theorem divide_run (h : Hash) (s : MachineState) :
    Exec h (divide.reserve 31) s (divide.next s) 31 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem registers (a : s.getReg .x5=w x) (b : s.getReg .x6=w (x/2^64))
    (c : s.getReg .x9=w den) (k : x < 2^128) (g : den<2^32) (p : 0<den) :
    (divide.next s).getReg .x5=w (x/den) ∧
    (divide.next s).getReg .x6=w (x/den/2^64) ∧ (divide.next s).getReg .x7=s.getReg .x7:=by
  obtain ⟨f,y⟩:=limits x g p
  have z : den<2^64:=by omega
  have n : x/2^64 < 2^64:=by omega
  have l:=split32 x
  obtain ⟨v,j,e⟩:=divide_regs s
  have first_reg :
      (rv64_remu (s.getReg .x6) (s.getReg .x9) <<< (32:Nat))+
      (s.getReg .x5 >>> (32:Nat))=w (first x den):=by
    rw [b,c,a,l.1,remN n p z,w_shl,w_add];rfl
  have second_reg : (rv64_remu (w (first x den)) (s.getReg .x9) <<< (32:Nat))+
      (s.getReg .x5-((s.getReg .x5 >>> (32:Nat)) <<< (32:Nat)))=w (second x den):=by
    rw [c,a,l.2,remN f p z,w_shl,w_add];rfl
  rw [first_reg,second_reg,c,divN f p z,divN y p z,w_shl,w_add] at v
  rw [b,c,divN n p z] at j
  have d : x/2^64/den=x/den/2^64:=by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm (2^64),← Nat.div_div_eq_div_mul]
  refine ⟨?_,?_,e⟩
  · exact v.trans ((congrArg w (quotient x p)).trans (Feed.w_mod _))
  · exact j.trans (congrArg w d)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def alignTop:=many [shr .x14 .x5 19,shl .x15 .x6 45,binary .ADD .x5 .x14 .x15,shr .x6 .x6 19]

theorem shift_down (x : Nat) (e : x<2^128) :
    (w x >>> (19:Nat))+(w (x/2^64) <<< (45:Nat))=w (x/2^19) ∧
    w (x/2^64) >>> (19:Nat)=w (x/2^19/2^64):=by
  have g : x/2^64<2^64:=by omega
  rw [Unpack.shr_word,w_shl,w_add,Feed.join_upper x (by decide : 19+45=64),
    Unpack.shr_word,w_nat g,Nat.div_div_eq_div_mul,Nat.mul_comm (2^64),← Nat.div_div_eq_div_mul]
  exact ⟨rfl,rfl⟩

theorem shift_run (a : Read s l c (w x) (w (x/2^64)) z₂) (e : x<2^128) :
    Read s (l++alignTop.reserve 6) (c+6) (w (x/2^19)) (w (x/2^19/2^64)) z₂:=by
  intro h t f
  obtain ⟨u,r,m,v,j,wz⟩:=a h f
  have k : Exec h (alignTop.reserve 6) u (alignTop.next u) 6 0 0:=
    Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)
  refine ⟨_,r.seq (k.runs 11),m,?_,?_,wz⟩
  · change (u.getReg .x5 >>> (19:Nat))+(u.getReg .x6 <<< (45:Nat))=_
    rw [v,j];exact (shift_down x e).1
  · change u.getReg .x6 >>> (19:Nat)=_
    rw [j];exact (shift_down x e).2

def quotientCode (l : Code) (den : Nat):=l++(literal .x9 den).reserve 5++divide.reserve 31

theorem div_run (a : Read s l c (w x) (w (x/2^64)) z₂)
    (e : x<2^128) (p : 0 < den) (g : den<2^22) :
    Read s (quotientCode l den) (c+5+31) (w (x/den)) (w (x/den/2^64)) z₂:=by
  intro h t f
  obtain ⟨u,r,m,b,j,y⟩:=a h f
  let v:=(literal .x9 den).next u
  have k : Exec h ((literal .x9 den).reserve 5) u v 5 0 0:=
    Pack.exec h trivial (by decide) (show 5≤5 by decide)
  have l : v.getReg .x9=w den:=by
    change w (den%2^22)=w den
    rw [Nat.mod_eq_of_lt g]
  obtain ⟨f₁,f₂,f₃⟩:=registers (s:=v) b j l e (by omega) p
  exact ⟨_,(r.seq (k.runs 11)).seq ((divide_run h v).runs 11),m,f₁,f₂,f₃.trans y⟩
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

open A156.Codec (cap carryRad highRad lowBits)
def stage : Slot → Code
  | .top=>Feed.direct Crown.lastAt ++ alignTop.reserve 6
  | .layer0=>Feed.sideCode 0
  | .layer1=>Feed.sideCode 1
  | .layer2=>Feed.sideCode 2
  | .layer3=>Feed.sideCode 3

def cost (p : Slot) := match p with
  | .top=>16
  | _=>43

def code (p : Slot):=quotientCode (stage p) (carryRad p)

theorem source (a : Crown.Ready s draw result) (p : Slot) :
    Wire.source result p < cap p ∧ cap p < 2^128 ∧
    ∃ z, Read s (stage p) (cost p) (w (Wire.source result p))
      (w (Wire.source result p/2^64)) z:=by
  have el:=a.short
  cases p with
  | top =>
    have b:=Feed.last a
    unfold NodeAt at b
    refine ⟨?_,by decide,_,shift_run b (by omega)⟩
    change (Wire.last result).toNat/2^19 < 176*2^101
    omega
  | layer0=>exact ⟨a.small 0,by decide,_,Feed.side a 0⟩
  | layer1=>exact ⟨a.small 1,by decide,_,Feed.side a 1⟩
  | layer2=>exact ⟨a.small 2,by decide,_,Feed.side a 2⟩
  | layer3=>exact ⟨a.small 3,by decide,_,Feed.side a 3⟩

def amount (o : Openings) (p : Slot) := Wire.source o p / carryRad p

theorem shape (p : Slot) :
    0<carryRad p ∧ carryRad p < 2^22 ∧ 64 ≤ lowBits p ∧ lowBits p < 128 ∧
    0<highRad p ∧ highRad p < 2^22:=by cases p <;> decide

theorem read (a : Crown.Ready s draw result) (p : Slot) :
    ∃ z,Read s (code p) (cost p+5+31) (w (amount result p)) (w (amount result p/2^64)) z:=by
  obtain ⟨e,g,z,b⟩:=source a p
  exact ⟨z,div_run b (e.trans g) (shape p).1 (shape p).2.1⟩

theorem untie (a : Sources s salt draw result) (p : Slot) :
    let t:=(Wire.value salt draw result).quot p
    t.lo.val=amount result p%2^(lowBits p) ∧ t.hi.val=amount result p/2^(lowBits p):=by
  have e:=(source a.toReady p).1
  have j : (Wire.small _ (Wire.cap_pos p) (Wire.source result p)).val=Wire.source result p:=
    Nat.mod_eq_of_lt e
  simp only [Wire.value,A156.Codec.strip,A156.Codec.Split.fromFin,j,amount,true_and]

def bitsAt (p : Slot):=lowBits p-64
def lowCode (p : Slot):=Feed.lowerCode (code p) (bitsAt p)

theorem lower_run (a : Sources s salt draw result) (p : Slot) :
    Action s (lowCode p) 22500 (scale ((Wire.value salt draw result).quot p).lo.val
      (2^(lowBits p))):=by
  obtain ⟨z,e⟩:=read a.toReady p
  have b:=shape p
  have u:=Feed.lower_run e (bits:=bitsAt p) (by cases p <;> decide)
  have d : 64+bitsAt p=lowBits p:=by unfold bitsAt;omega
  rw [d,← (untie a p).1] at u
  exact u.relax (by cases p <;> decide)
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

open A156.Codec (cap carryRad highRad lowBits)
def chooseQ (p : Slot) := many [literal .x12 (highRad p),shr .x13 .x6 (BitVec.ofNat 6 (bitsAt p))]
def highCode (p : Slot) := Feed.readStep (code p) (chooseQ p) 6

theorem upper_move (x : Nat) (g : x<2^128) (p : Slot) :
    Feed.Move (chooseQ p) 6 z₀ (w (x/2^64)) z₂ (highRad p) (x/2^(lowBits p)):=by
  have b:=shape p
  have j : bitsAt p<64:=by unfold bitsAt;omega
  have d : 64+bitsAt p=lowBits p:=by unfold bitsAt;omega
  refine ⟨fun h st=>((chooseQ p).run h st ⟨trivial,trivial,trivial⟩ 2).weaken
    (show 6≤11 by decide) le_rfl le_rfl,
    fun _ _=>rfl,?_⟩
  intro s _ l _
  constructor
  · change w (highRad p%2^22)=w (highRad p)
    rw [Nat.mod_eq_of_lt (by omega)]
  · change s.getReg .x6 >>> (BitVec.ofNat 6 (bitsAt p)).toNat=_
    rw [l,Unpack.shr_word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt j,w_nat (by omega),
      Nat.div_div_eq_div_mul,← Nat.pow_add,d]

theorem upper_run (a : Sources s salt draw result) (p : Slot) :
    Action s (highCode p) 7350
      (scale ((Wire.value salt draw result).quot p).hi.val (highRad p)):=by
  obtain ⟨z,e⟩:=read a.toReady p
  obtain ⟨j,k,_⟩:=source a.toReady p
  have b:=shape p
  have g : amount result p < 2^128:=Nat.lt_of_le_of_lt (Nat.div_le_self ..) (j.trans k)
  have y:=((Wire.value salt draw result).quot p).hi.isLt
  rw [(untie a p).2] at y ⊢
  exact (e.step (upper_move _ g p) (by omega) y).relax (by cases p <;> decide)

theorem code_ok (p : Slot) : Checked (code p) 99:=by
  have h : Checked (stage p) 72:=by
    cases p with
    | top=>exact (Feed.checked.2.1.append
        (show Checked (alignTop.reserve 6) 9 by unfold Checked;decide +kernel)).relax (by decide)
    | layer0=>exact Feed.checked.1 0
    | layer1=>exact Feed.checked.1 1
    | layer2=>exact Feed.checked.1 2
    | layer3=>exact Feed.checked.1 3
  have y : Checked ((literal .x9 (carryRad p)).reserve 5) 8:=by cases p <;> unfold Checked <;> decide +kernel
  exact (h.append y).append (show Checked (divide.reserve 31) 19 by unfold Checked;decide +kernel)

theorem checked (p : Slot) : Checked (lowCode p) 423 ∧ Checked (highCode p) 142:=by
  have e : Checked ((Feed.wide (bitsAt p)).reserve 11) 11 ∧ Checked ((chooseQ p).reserve 6) 9:=by
    cases p <;> unfold Checked <;> decide +kernel
  exact ⟨Feed.check_low (code_ok p) e.1,Feed.check (code_ok p) e.2⟩
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

/-- All five nonce words lie on one signed-offset load page. The digit
has base 7 * 8 * 8 * 12 * 22 and fits in a single register. -/
def collectNonces := many [
  Feed.page (nonceAt 0),
  load .eight .x13 .x24 (BitVec.ofNat 12 (nonceAt 0)),
  load .eight .x14 .x24 (BitVec.ofNat 12 (nonceAt 4)),
  load .eight .x15 .x24 (BitVec.ofNat 12 (nonceAt 3)),
  load .eight .x16 .x24 (BitVec.ofNat 12 (nonceAt 2)),
  load .eight .x17 .x24 (BitVec.ofNat 12 (nonceAt 1)),
  li .x18 12, binary .MUL .x13 .x18 .x13, binary .ADD .x13 .x14 .x13,
  shl .x13 .x13 3, binary .ADD .x13 .x15 .x13,
  shl .x13 .x13 3, binary .ADD .x13 .x16 .x13,
  li .x18 7, binary .MUL .x13 .x18 .x13, binary .ADD .x13 .x17 .x13,
  literal .x12 118272]

def nonces := ShortDebit.reserve collectNonces 32 ++ Mill.prepaidDigit

def nFold (v : CodecValue) (x : Nat) := v.nonces.n0.val+7*(v.nonces.n1.val+8*(
  v.nonces.n2.val+8*(v.nonces.n3.val+12*(v.nonces.n4.val+22*x))))

def combinedDigit (o : Openings) := (Wire.rowAt o 0).nonce+7*((Wire.rowAt o 1).nonce+
  8*((Wire.rowAt o 2).nonce+8*((Wire.rowAt o 3).nonce+12*o.fts.nonce)))

def nonceAddr (i : Nat) := Feed.atPage (nonceAt 0) (nonceAt i)
theorem nonceAddr_eq (i : Fin 5) : nonceAddr i.val = w (nonceAt i.val) := by
  have b : ∀ j : Fin 5, nonceAddr j.val = w (nonceAt j.val) := by decide +kernel
  exact b i

theorem collect_access (t : MachineState) : collectNonces.ok t := by
  change True ∧ accessValid (nonceAddr 0) 8 = true ∧
    accessValid (nonceAddr 4) 8 = true ∧ accessValid (nonceAddr 3) 8 = true ∧
    accessValid (nonceAddr 2) 8 = true ∧ accessValid (nonceAddr 1) 8 = true ∧
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True
  decide +kernel

theorem collect_value (a : Sources s salt draw result) (f : Frame s t) :
    (collectNonces.next t).getReg .x13 = w (combinedDigit result) := by
  have move (i : Fin 5) : rd t (nonceAt i.val) = rd s (nonceAt i.val) := by
    exact f _ (by unfold nonceAt;omega) (.inr (by unfold nonceAt;omega))
  have g₀ := (move 0).trans a.head
  have g₄ := (move 4).trans (a.nonce 3)
  have g₃ := (move 3).trans (a.nonce 2)
  have g₂ := (move 2).trans (a.nonce 1)
  have g₁ := (move 1).trans (a.nonce 0)
  change t.getMem (nonceAddr (1:Fin 5).val)+w 7*(t.getMem (nonceAddr (2:Fin 5).val)+
    ((t.getMem (nonceAddr (3:Fin 5).val)+((t.getMem (nonceAddr (4:Fin 5).val)+
    w 12*t.getMem (nonceAddr (0:Fin 5).val)) <<< (3:Nat))) <<< (3:Nat)))=_
  simp only [nonceAddr_eq,as_rd]
  rw [g₀,g₄,g₃,g₂,g₁,w_mul,w_add,w_shl,w_add,w_shl,w_add,w_mul,w_add]
  unfold combinedDigit
  congr 1
  ring

theorem nonce_runs (a : Sources s salt draw result) :
    Action s nonces 36220 (nFold (Wire.value salt draw result)):=by
  have p₀ : (Wire.rowAt result 0).nonce < 7 := a.max 0
  have p₁ : (Wire.rowAt result 1).nonce < 8 := a.max 1
  have p₂ : (Wire.rowAt result 2).nonce < 8 := a.max 2
  have p₃ : (Wire.rowAt result 3).nonce < 12 := a.max 3
  have p₄ : result.fts.nonce < 22 := a.limit
  have small : combinedDigit result < 118272 := by unfold combinedDigit;omega
  have fold (y : Nat) : scale (combinedDigit result) 118272 y =
      nFold (Wire.value salt draw result) y := by
    simp only [scale,combinedDigit,nFold,Wire.value,Wire.small,Nat.mod_eq_of_lt p₀,
      Nat.mod_eq_of_lt p₁,Nat.mod_eq_of_lt p₂,Nat.mod_eq_of_lt p₃,Nat.mod_eq_of_lt p₄]
    ring
  intro h t x f held
  let v:=collectNonces.next t
  have prep : Runs h (ShortDebit.reserve collectNonces 32) t v 0 2 32 0 0 :=
    ShortDebit.run_reserve (a:=collectNonces) (p:=0) (q:=2) (n:=32) h
      (collect_access t) (by decide) (by decide +kernel)
  have same (i : Nat) : rd v i=rd t i:=rfl
  have eq : Mill.words v 80 344=Mill.words t 80 344:=Mill.words_copy (fun i _ _=>same i)
  have loc : Frame t v:=fun i _ _=>same i
  have mulReg : v.getReg .x12=w 118272:=rfl
  obtain ⟨v',j,i,z,_,_⟩:=Mill.prepaid_run (s:=v) (x:=x) h mulReg (collect_value a f)
    (by decide) small (by unfold Mill.Holds;rw [eq];exact held)
  rw [fold] at z
  exact ⟨v',(prep.seq j).adjust (by decide) rfl rfl,(f.trans loc).trans i,z⟩

theorem nonce_ok : Checked nonces 295:=by
  unfold Checked
  decide +kernel
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value


attribute [local irreducible] Feed.chains Feed.tops Feed.matchesCode Feed.saltCode Spool.stream
  highCode lowCode nonces

def highParts := highCode .layer3 ++ highCode .layer2 ++ highCode .layer1 ++ highCode .layer0 ++ highCode .top
def lowParts := lowCode .layer3 ++ lowCode .layer2 ++ lowCode .layer1 ++ lowCode .layer0 ++ lowCode .top

def highSum (v : CodecValue) (x : Nat):=
  (v.quot .top).hi.val+174*((v.quot .layer0).hi.val+197*((v.quot .layer1).hi.val+
    186*((v.quot .layer2).hi.val+201*((v.quot .layer3).hi.val+161*x))))
def lowSum (v : CodecValue) (x : Nat):=
  (v.quot .top).lo.val+2^84*((v.quot .layer0).lo.val+2^104*((v.quot .layer1).lo.val+
    2^104*((v.quot .layer2).lo.val+2^104*((v.quot .layer3).lo.val+2^104*x))))

theorem high_parts (a : Sources s salt draw result) :
    Action s highParts 36750 (highSum (Wire.value salt draw result)):=
  ((((upper_run a .layer3).seq (upper_run a .layer2)).seq
    (upper_run a .layer1)).seq (upper_run a .layer0)).seq (upper_run a .top)

theorem low_parts (a : Sources s salt draw result) :
    Action s lowParts 112500 (lowSum (Wire.value salt draw result)):=
  ((((lower_run a .layer3).seq (lower_run a .layer2)).seq
    (lower_run a .layer1)).seq (lower_run a .layer0)).seq (lower_run a .top)

theorem parts_ok : Checked highParts 710 ∧ Checked lowParts 2115 :=
  ⟨(((((checked .layer3).2.append (checked .layer2).2).append
    (checked .layer1).2).append (checked .layer0).2).append (checked .top).2),
   (((((checked .layer3).1.append (checked .layer2).1).append
    (checked .layer1).1).append (checked .layer0).1).append (checked .top).1)⟩

def allFields := highParts ++ nonces ++ Feed.matchesCode ++ Feed.tops ++ lowParts ++
  Spool.stream ++ Feed.chains ++ Feed.saltCode
def program := Mill.compute allFields

theorem program_ok : Checked program 43935:=by
  obtain ⟨a,b,c⟩:=Feed.sizes
  obtain ⟨x,y⟩:=parts_ok
  have r:=((((((x.append nonce_ok).append c).append b).append y).append Spool.checked).append
    a).append Feed.low_checked.1
  exact Mill.compute_ok r

open Mill (compute zero_run stop_run words words_copy exact_bytes Holds)

theorem compute_run {f : Nat→Nat} (h : Hash) (a : Action s l c f)
    (e : f 0=expectedRank value) :
    ∃ t, Exec h (compute l) s t (3104+c+3) 0 0 ∧ Frame s t ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2740=A156.Codec.encode value := by
  obtain ⟨u,r,m,y⟩:=zero_run h s
  obtain ⟨v,p,m',q⟩:=a h m y
  obtain ⟨t,z,k,b⟩:=stop_run h v
  have eq : words t 80 344=words v 80 344:=words_copy (fun i _ _=>b i)
  rw [e] at q
  refine ⟨t,(r.pre p).pre z,m'.trans (fun i _ _=>b i),k,exact_bytes _ ?_⟩
  unfold Holds;rw [eq];exact q
end

section
variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {nd : Node} {p₀ : Position} {value : CodecValue} {result : Openings}
    {draw : Draw} {salt : Salt} {level : Layer} {part : Slot} {mult cin cout : Nat}
    {s₀ s₁ : MachineState} {src dst hi lo : Nat}


variable {z₀ z₁ z₂ : Word} {α : Type} {bits offset : Nat} {pack : Pack}

variable {den : Nat}

attribute [local irreducible] Wire.value

def compiled (v : CodecValue) :=
  scale v.salt.val (2^97) ∘ (radixFold (fun i=>(v.chain i).lo) ∘
    (scale v.stream.toNat (2^4171) ∘ (lowSum v ∘ (radixFold (fun i=>(v.chain i).hi) ∘
      (radixFold v.matched ∘ (nFold v ∘ highSum v))))))

attribute [local irreducible] radixFold
theorem encoding (v : CodecValue) : compiled v 0=expectedRank v:=by
  rfl

theorem action (a : Sources s salt draw result) :
    Action s allFields 5048554 (compiled (Wire.value salt draw result)):=by
  obtain ⟨x,y,z⟩:=Feed.fold_run a
  have q:=Feed.salt_run a
  have b : salt.toFin.val=(Wire.value salt draw result).salt.val:=by rw [Wire.value]
  rw [b] at q
  exact (((((((high_parts a).seq (nonce_runs a)).seq z).seq y).seq
    (low_parts a)).seq (Spool.run a)).seq x).seq q

theorem run (h : Hash) (a : Sources s salt draw result) :
    ∃ t, Exec h program s t 5051661 0 0 ∧ Frame s t ∧ t.getReg .x10=0 ∧
      readBuffer t 80 2740=A156.Codec.encode (Wire.value salt draw result):=
  compute_run h (action a) (encoding _)
end

end Slice

end A156.Sign

end

