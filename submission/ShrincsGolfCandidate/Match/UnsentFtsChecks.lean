import ShrincsGolfCandidate.Match.UnsentInteger

/-! Closed checks above the first join of each few-time tree. -/
namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

/-! F with 16 owners. -/

def startF1 (_ : ℕ) := 18460703601730371224
def hullF1l : Hull :=
  (.fork 34 (.fork 7 (.ray 18462612055655043216 4403056351043 418554656744872)
    (.fork 17 (.ray 18467064055457821902 1858082479554 191017368064705)
    (.ray 18468766844362838998 1456744554733 183908496236323)))
    (.fork 80 (.ray 18474612277461989799 784107725537 97534137383589)
    (.fork 98 (.ray 18476300707532137645 694280456577 86715909844029)
    (.ray 18481857779646201144 471416898530 81955110659025))))
def hullF1r : Hull :=
  (.fork 366 (.fork 172 (.ray 18484249733543721122 399346166915 66134315894736)
    (.fork 291 (.ray 18485693640238891320 365527329070 56944677937912)
    (.ray 18493819100370620966 256567229256 42250470567154)))
    (.fork 455 (.ray 18496541576791797385 227174924145 48168547867907)
    (.fork 712 (.ray 18498212695825799613 212587703914 51036572015869)
    (.ray 18509469898618407894 150877048890 32556959905003))))
def hullF1 := Hull.fork 129 hullF1l hullF1r
def outF1 := row (curve 8 1 startF1 hullF1) 836

def gF2 := grid Nat.mul rate 836 outF1 outF1
def startF2 (_ : ℕ) := 18503526735120925513
def hullF2ll : Hull :=
  (.fork 11 (.fork 4 (.ray 18507357808743691457 13624900280678 770873921299787)
    (.ray 18514650395847698627 6076627559874 842359413505555))
    (.fork 23 (.ray 18521370484706613559 3776618860442 273181810019823)
    (.ray 18529289421534081674 2426357674759 174815117806209)))
def hullF2lr : Hull :=
  (.fork 125 (.fork 72 (.ray 18539144957920885570 1442714931648 215212056265830)
    (.ray 18547749674387396233 979604412162 100052892852816))
    (.fork 216 (.ray 18556020654015641009 718698762812 101070552980659)
    (.fork 292 (.ray 18563223030957679819 582473856693 87827131343274)
    (.ray 18569448788950801941 498912654919 91259359240136))))
def hullF2l := Hull.fork 40 hullF2ll hullF2lr
def hullF2rl : Hull :=
  (.fork 538 (.fork 438 (.ray 18579183318167482403 386846994158 55226766576005)
    (.ray 18584529135403559191 338762029366 65349113272422))
    (.fork 694 (.ray 18591666546796305347 286971719396 42776247287034)
    (.ray 18597474923477004677 254096280241 36734069753099)))
def hullF2rr : Hull :=
  (.fork 1330 (.fork 1071 (.ray 18604274740331754057 222512189183 54571112450767)
    (.ray 18610654489831056057 199212562786 32874129620785))
    (.fork 1618 (.ray 18617012643646753483 180336379720 39185247794519)
    (.fork 2019 (.ray 18624064741035498738 163248790114 31977624281558)
    (.ray 18645722537224675370 121101589765 32339944140588))))
def hullF2r := Hull.fork 844 hullF2rl hullF2rr
def hullF2 := Hull.fork 340 hullF2l hullF2r
def outF2 := row (curve 8 1 startF2 hullF2) 2228

def gF3 := grid Nat.mul rate 2228 outF2 outF2
def startF3 (_ : ℕ) := 18638290629533612796
def hullF3llll : Hull :=
  (.ray 18648427230779705891 15233614379766 1248171818849395)
def hullF3lllr : Hull :=
  (.fork 8 (.ray 18658908268157518085 7844774308472 1318990837628923)
    (.ray 18673105888852892303 4316981622362 957244117852767))
def hullF3lll := Hull.fork 3 hullF3llll hullF3lllr
def hullF3llrl : Hull :=
  (.ray 18685254256786329095 2804371676143 399480390483875)
def hullF3llrr : Hull :=
  (.fork 55 (.ray 18702161821448046972 1667482471010 220190829256422)
    (.ray 18714415165296875298 1223368917134 308138026671647))
def hullF3llr := Hull.fork 29 hullF3llrl hullF3llrr
def hullF3ll := Hull.fork 15 hullF3lll hullF3llr
def hullF3lrll : Hull :=
  (.ray 18733472267286613429 812494128108 203743017029703)
def hullF3lrlr : Hull :=
  (.fork 236 (.ray 18753346259631636128 570297623890 104803782843272)
    (.ray 18774894520841494449 391539404924 132589055130927))
def hullF3lrl := Hull.fork 160 hullF3lrll hullF3lrlr
def hullF3lrrl : Hull :=
  (.ray 18795299064460015450 287257675055 67110986573323)
def hullF3lrrr : Hull :=
  (.fork 854 (.ray 18817396396912507280 213094143589 73116079805315)
    (.ray 18832505414704139337 178530400741 63285246825906))
def hullF3lrr := Hull.fork 583 hullF3lrrl hullF3lrrr
def hullF3lr := Hull.fork 381 hullF3lrl hullF3lrr
def hullF3l := Hull.fork 91 hullF3ll hullF3lr
def hullF3rlll : Hull :=
  (.ray 18843343303593354963 158077983551 43107232741717)
def hullF3rllr : Hull :=
  (.fork 1509 (.ray 18856442797183117530 138428937834 56944575643455)
    (.ray 18868697403192272172 122570538503 52100243011797))
def hullF3rll := Hull.fork 1304 hullF3rlll hullF3rllr
def hullF3rlrl : Hull :=
  (.ray 18879833211361854399 110956492225 34649302815431)
def hullF3rlrr : Hull :=
  (.fork 2741 (.ray 18896901590862216753 96095822709 38063179453050)
    (.ray 18909682996329160135 86990361106 33170268225951))
def hullF3rlr := Hull.fork 2244 hullF3rlrl hullF3rlrr
def hullF3rl := Hull.fork 1870 hullF3rll hullF3rlr
def hullF3rrll : Hull :=
  (.ray 18928138827344445136 76177485436 32632910583431)
def hullF3rrlr : Hull :=
  (.fork 4713 (.ray 18941171797202826854 69726355462 35483041602170)
    (.ray 18955428122006998939 63821542785 27385104072551))
def hullF3rrl := Hull.fork 3947 hullF3rrll hullF3rrlr
def hullF3rrrl : Hull :=
  (.ray 18971830244461966382 57774197636 27047274672479)
def hullF3rrrr : Hull :=
  (.fork 7767 (.ray 18985637332167637303 53469726654 22492399369130)
    (.ray 19031561161240339579 41920492768 21997126673152))
def hullF3rrr := Hull.fork 6263 hullF3rrrl hullF3rrrr
def hullF3rr := Hull.fork 5298 hullF3rrl hullF3rrr
def hullF3r := Hull.fork 3334 hullF3rl hullF3rr
def hullF3 := Hull.fork 1034 hullF3l hullF3r
def outF3 := row (curve 9 1 startF3 hullF3) 8758

def faceF := curve 9 1 startF3 hullF3
def stepF (s : ℕ) := 4 + s/400

-- Group the numerical proofs by grid so Lean can reuse the same worker
-- across kernel reductions. Each check still has its own proof.
mutual
  theorem hullF2ll_ok : hullF2ll.valid 8 gF2 = true := by decide +kernel
  theorem hullF2lr_ok : hullF2lr.valid 8 gF2 = true := by decide +kernel
  theorem hullF2l_ok : hullF2l.valid 8 gF2 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF2ll_ok, hullF2lr_ok⟩
  theorem hullF2rl_ok : hullF2rl.valid 8 gF2 = true := by decide +kernel
  theorem hullF2rr_ok : hullF2rr.valid 8 gF2 = true := by decide +kernel
  theorem hullF2r_ok : hullF2r.valid 8 gF2 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF2rl_ok, hullF2rr_ok⟩
  theorem hullF2_ok : hullF2.valid 8 gF2 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF2l_ok, hullF2r_ok⟩
  theorem cdfF2 : segment (cdf 8 gF2) startF2 1 1 = true := by decide +kernel
end

mutual
  theorem hullF3llll_ok : hullF3llll.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lllr_ok : hullF3lllr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lll_ok : hullF3lll.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3llll_ok, hullF3lllr_ok⟩
  theorem hullF3llrl_ok : hullF3llrl.valid 9 gF3 = true := by decide +kernel
  theorem hullF3llrr_ok : hullF3llrr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3llr_ok : hullF3llr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3llrl_ok, hullF3llrr_ok⟩
  theorem hullF3ll_ok : hullF3ll.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3lll_ok, hullF3llr_ok⟩
  theorem hullF3lrll_ok : hullF3lrll.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lrlr_ok : hullF3lrlr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lrl_ok : hullF3lrl.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3lrll_ok, hullF3lrlr_ok⟩
  theorem hullF3lrrl_ok : hullF3lrrl.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lrrr_ok : hullF3lrrr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3lrr_ok : hullF3lrr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3lrrl_ok, hullF3lrrr_ok⟩
  theorem hullF3lr_ok : hullF3lr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3lrl_ok, hullF3lrr_ok⟩
  theorem hullF3l_ok : hullF3l.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3ll_ok, hullF3lr_ok⟩
  theorem hullF3rlll_ok : hullF3rlll.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rllr_ok : hullF3rllr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rll_ok : hullF3rll.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rlll_ok, hullF3rllr_ok⟩
  theorem hullF3rlrl_ok : hullF3rlrl.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rlrr_ok : hullF3rlrr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rlr_ok : hullF3rlr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rlrl_ok, hullF3rlrr_ok⟩
  theorem hullF3rl_ok : hullF3rl.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rll_ok, hullF3rlr_ok⟩
  theorem hullF3rrll_ok : hullF3rrll.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rrlr_ok : hullF3rrlr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rrl_ok : hullF3rrl.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rrll_ok, hullF3rrlr_ok⟩
  theorem hullF3rrrl_ok : hullF3rrrl.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rrrr_ok : hullF3rrrr.valid 9 gF3 = true := by decide +kernel
  theorem hullF3rrr_ok : hullF3rrr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rrrl_ok, hullF3rrrr_ok⟩
  theorem hullF3rr_ok : hullF3rr.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rrl_ok, hullF3rrr_ok⟩
  theorem hullF3r_ok : hullF3r.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3rl_ok, hullF3rr_ok⟩
  theorem hullF3_ok : hullF3.valid 9 gF3 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF3l_ok, hullF3r_ok⟩
  theorem cdfF3 : segment (cdf 9 gF3) startF3 1 1 = true := by decide +kernel
end

mutual
  theorem monoFa : segment faceF (later faceF) 3000 1 = true := by decide +kernel
  theorem monoFb : segment faceF (later faceF) 3000 3001 = true := by decide +kernel
  theorem monoFc : segment faceF (later faceF) 2757 6001 = true := by decide +kernel
end

/-! F with 32 owners. -/

def startF51 (_ : ℕ) := 18460703185858951894
def hullF51l : Hull :=
  (.fork 15 (.fork 6 (.ray 18462448268230583523 4616820880585 357806541349847)
    (.fork 9 (.ray 18465384366708362322 2626357832458 269384892066101)
    (.ray 18467391252793877509 1744281947413 189909120901155)))
    (.fork 23 (.ray 18467948546749125716 1596566523497 177898107616391)
    (.fork 31 (.ray 18468611827014356577 1477614213429 191054633745230)
    (.ray 18471888257912554441 1072144979634 106119266327981))))
def hullF51r : Hull :=
  (.fork 86 (.fork 43 (.ray 18473577644180589610 878591030129 118432377576335)
    (.fork 60 (.ray 18474678496070085237 777939767300 106351645643090)
    (.ray 18475192375169805571 744271071449 87726682699762)))
    (.fork 96 (.ray 18476058085702252786 704226878632 90736717335017)
    (.fork 119 (.ray 18481098865837261512 499801593605 69892862913536)
    (.ray 18483546158338029476 418734073562 61634734480270))))
def hullF51 := Hull.fork 35 hullF51l hullF51r
def outF51 := row (curve 8 1 startF51 hullF51) 147

def gF52 := grid Nat.mul rate 147 outF51 outF51
def startF52 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 39563034203064392413979171 + x*(0 + x*(145189325759222427143919478 + x*(32331505012024292952284657 + x*(27649267239586974358513638 + x*(2127571240556764545218781 + x*(213554365301683625923221 + x*(3038577414373054207566 + x*(53717743543817669254 + x*(127996793559947130)))))))))
  let v := 0 + x*(58390598245004575344387999 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(976630319267199))))))))))
  S + 22098613576985 + (a - v) / d
def hullF52l : Hull :=
  (.fork 136 (.fork 106 (.ray 18511614038020395130 7253996451486 85582434079687)
    (.ray 18513814606934959345 5944435067952 82974303798193))
    (.fork 183 (.ray 18515797663290265649 5035643326032 67545745525118)
    (.fork 231 (.ray 18517746853783459073 4361207520009 74702730777894)
    (.ray 18519893938907963402 3777100521448 73048197386304))))
def hullF52r : Hull :=
  (.fork 561 (.fork 381 (.ray 18521968278213009673 3344396425596 54725861588869)
    (.fork 467 (.ray 18524295852172955898 2961262849116 49140281336430)
    (.ray 18527026752389768395 2593178769390 48506075235009)))
    (.fork 621 (.ray 18531852434806265853 2055675599307 40971688490189)
    (.fork 777 (.ray 18534964649768944938 1741401662867 32244092309177)
    (.ray 18537429959903368400 1541906937279 32233924597939))))
def hullF52 := Hull.fork 300 hullF52l hullF52r
def outF52 := row (curve 4 80 startF52 hullF52) 836

def gF53 := grid Nat.mul rate 836 outF52 outF52
def startF53 (_ : ℕ) := 18561670643295578812
def hullF53ll : Hull :=
  (.fork 8 (.fork 4 (.ray 18566605956508805951 13188822609746 835851429223146)
    (.ray 18571594763561884975 8017503328307 916626241755087))
    (.fork 14 (.ray 18577610381352989220 5038292719775 940307755070088)
    (.ray 18585081721389021245 3131294640399 282275574170823)))
def hullF53lr : Hull :=
  (.fork 79 (.fork 46 (.ray 18594252797881350421 1761696525091 150530022416643)
    (.ray 18601090074466585750 1170021619888 202062286888714))
    (.fork 134 (.ray 18608207351948424364 821249688629 81583539747001)
    (.fork 217 (.ray 18616101780873113614 589337349856 89406307485832)
    (.ray 18623484988758260297 451933946570 66672336155841))))
def hullF53l := Hull.fork 26 hullF53ll hullF53lr
def hullF53rl : Hull :=
  (.fork 469 (.fork 361 (.ray 18627695372421694396 395758693208 47452931195111)
    (.ray 18633271573780889053 335254670863 54218211685521))
    (.fork 575 (.ray 18637835812099725390 296847943689 73440684915654)
    (.fork 720 (.ray 18644107315977299116 254262391335 37192927068972)
    (.ray 18648976245721594729 227638147753 38351512055577))))
def hullF53rr : Hull :=
  (.fork 1251 (.fork 1059 (.ray 18655652706478505006 197150023849 48736862341794)
    (.ray 18661266643343599895 176506112534 29583814953168))
    (.fork 1501 (.ray 18669868527470044407 149521664788 28307254631964)
    (.fork 1983 (.ray 18678101660285919271 128071414520 28486391787304)
    (.ray 18688649048725999593 107298307558 23544060421683))))
def hullF53r := Hull.fork 863 hullF53rl hullF53rr
def hullF53 := Hull.fork 294 hullF53l hullF53r
def outF53 := row (curve 8 1 startF53 hullF53) 2228

def gF54 := grid Nat.mul rate 2228 outF53 outF53
def startF54 (_ : ℕ) := 18759021949100223475
def hullF54llll : Hull :=
  (.ray 18770339735308319002 11830308800956 958134296006978)
def hullF54lllr : Hull :=
  (.fork 9 (.ray 18780864313668377958 6025177815776 1202018443453171)
    (.ray 18791866509345855035 3703451816472 807829748048818))
def hullF54lll := Hull.fork 4 hullF54llll hullF54lllr
def hullF54llrl : Hull :=
  (.ray 18802815959036079069 2405814128157 347468231214909)
def hullF54llrr : Hull :=
  (.fork 52 (.ray 18817631228184328724 1478764108785 172629910801416)
    (.ray 18827957712888456840 1084913381647 263205962311563))
def hullF54llr := Hull.fork 31 hullF54llrl hullF54llrr
def hullF54ll := Hull.fork 16 hullF54lll hullF54llr
def hullF54lrll : Hull :=
  (.ray 18845993013709861788 689355145224 181628260651045)
def hullF54lrlr : Hull :=
  (.fork 247 (.ray 18861182330622484402 500190544609 92518334975107)
    (.ray 18878968152307792571 358941956466 121875766801542))
def hullF54lrl := Hull.fork 156 hullF54lrll hullF54lrlr
def hullF54lrrl : Hull :=
  (.ray 18895606460604338025 275255004650 66739004830805)
def hullF54lrrr : Hull :=
  (.fork 761 (.ray 18912038947879249333 218201306954 75726824562020)
    (.ray 18928163660653937394 176842598559 62062951642010))
def hullF54lrr := Hull.fork 563 hullF54lrrl hullF54lrrr
def hullF54lr := Hull.fork 388 hullF54lrl hullF54lrr
def hullF54l := Hull.fork 89 hullF54ll hullF54lr
def hullF54rlll : Hull :=
  (.ray 18941386158254345884 151472910477 41626212029917)
def hullF54rllr : Hull :=
  (.fork 1464 (.ray 18950614682694681747 137120249441 44722813220673)
    (.ray 18964361881621595218 118755405077 57062796596252))
def hullF54rll := Hull.fork 1257 hullF54rlll hullF54rllr
def hullF54rlrl : Hull :=
  (.ray 18974642641196085779 107502857874 34043466157687)
def hullF54rlrr : Hull :=
  (.fork 2540 (.ray 18989387011483284261 94140285037 32689925340516)
    (.ray 18999743438979092077 86167966037 42963589650596))
def hullF54rlr := Hull.fork 2155 hullF54rlrl hullF54rlrr
def hullF54rl := Hull.fork 1781 hullF54rll hullF54rlr
def hullF54rrll : Hull :=
  (.ray 19018883552365623864 73806383257 25764952460887)
def hullF54rrlr : Hull :=
  (.fork 4284 (.ray 19030395636641449693 67556051304 29563101543033)
    (.ray 19047368037129544145 59816839723 31075121792458))
def hullF54rrl := Hull.fork 3599 hullF54rrll hullF54rrlr
def hullF54rrrl : Hull :=
  (.fork 5643 (.ray 19058385454814146209 55360181537 21265278471803)
    (.ray 19070294766182104562 51235567008 28152143154066))
def hullF54rrrr : Hull :=
  (.fork 8321 (.ray 19094908030526261595 44373464453 24033741702419)
    (.ray 19118411764810724584 38857856194 17620140686788))
def hullF54rrr := Hull.fork 7005 hullF54rrrl hullF54rrrr
def hullF54rr := Hull.fork 4825 hullF54rrl hullF54rrr
def hullF54r := Hull.fork 3022 hullF54rl hullF54rr
def hullF54 := Hull.fork 1017 hullF54l hullF54r
def outF54 := row (curve 9 1 startF54 hullF54) 8758

def faceF5 := curve 9 1 startF54 hullF54

mutual
  theorem hullF52l_ok : hullF52l.valid 4 gF52 = true := by decide +kernel
  theorem hullF52r_ok : hullF52r.valid 4 gF52 = true := by decide +kernel
  theorem hullF52_ok : hullF52.valid 4 gF52 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF52l_ok, hullF52r_ok⟩
  theorem cdfF52a : segment (cdf 4 gF52) startF52 40 1 = true := by decide +kernel
  theorem cdfF52b : segment (cdf 4 gF52) startF52 40 41 = true := by decide +kernel
  theorem hullF53ll_ok : hullF53ll.valid 8 gF53 = true := by decide +kernel
  theorem hullF53lr_ok : hullF53lr.valid 8 gF53 = true := by decide +kernel
  theorem hullF53l_ok : hullF53l.valid 8 gF53 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF53ll_ok, hullF53lr_ok⟩
  theorem hullF53rl_ok : hullF53rl.valid 8 gF53 = true := by decide +kernel
  theorem hullF53rr_ok : hullF53rr.valid 8 gF53 = true := by decide +kernel
  theorem hullF53r_ok : hullF53r.valid 8 gF53 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF53rl_ok, hullF53rr_ok⟩
  theorem hullF53_ok : hullF53.valid 8 gF53 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF53l_ok, hullF53r_ok⟩
  theorem cdfF53 : segment (cdf 8 gF53) startF53 1 1 = true := by decide +kernel
end

mutual
  theorem hullF54llll_ok : hullF54llll.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lllr_ok : hullF54lllr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lll_ok : hullF54lll.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54llll_ok, hullF54lllr_ok⟩
  theorem hullF54llrl_ok : hullF54llrl.valid 9 gF54 = true := by decide +kernel
  theorem hullF54llrr_ok : hullF54llrr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54llr_ok : hullF54llr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54llrl_ok, hullF54llrr_ok⟩
  theorem hullF54ll_ok : hullF54ll.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54lll_ok, hullF54llr_ok⟩
  theorem hullF54lrll_ok : hullF54lrll.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lrlr_ok : hullF54lrlr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lrl_ok : hullF54lrl.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54lrll_ok, hullF54lrlr_ok⟩
  theorem hullF54lrrl_ok : hullF54lrrl.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lrrr_ok : hullF54lrrr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54lrr_ok : hullF54lrr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54lrrl_ok, hullF54lrrr_ok⟩
  theorem hullF54lr_ok : hullF54lr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54lrl_ok, hullF54lrr_ok⟩
  theorem hullF54l_ok : hullF54l.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54ll_ok, hullF54lr_ok⟩
  theorem hullF54rlll_ok : hullF54rlll.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rllr_ok : hullF54rllr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rll_ok : hullF54rll.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rlll_ok, hullF54rllr_ok⟩
  theorem hullF54rlrl_ok : hullF54rlrl.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rlrr_ok : hullF54rlrr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rlr_ok : hullF54rlr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rlrl_ok, hullF54rlrr_ok⟩
  theorem hullF54rl_ok : hullF54rl.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rll_ok, hullF54rlr_ok⟩
  theorem hullF54rrll_ok : hullF54rrll.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rrlr_ok : hullF54rrlr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rrl_ok : hullF54rrl.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rrll_ok, hullF54rrlr_ok⟩
  theorem hullF54rrrl_ok : hullF54rrrl.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rrrr_ok : hullF54rrrr.valid 9 gF54 = true := by decide +kernel
  theorem hullF54rrr_ok : hullF54rrr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rrrl_ok, hullF54rrrr_ok⟩
  theorem hullF54rr_ok : hullF54rr.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rrl_ok, hullF54rrr_ok⟩
  theorem hullF54r_ok : hullF54r.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54rl_ok, hullF54rr_ok⟩
  theorem hullF54_ok : hullF54.valid 9 gF54 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF54l_ok, hullF54r_ok⟩
  theorem cdfF54 : segment (cdf 9 gF54) startF54 1 1 = true := by decide +kernel
end

mutual
  theorem monoF5a : segment faceF5 (later faceF5) 3000 1 = true := by decide +kernel
  theorem monoF5b : segment faceF5 (later faceF5) 3000 3001 = true := by decide +kernel
  theorem monoF5c : segment faceF5 (later faceF5) 2757 6001 = true := by decide +kernel
end

/-! F with 64 owners. -/

def startF61 (_ : ℕ) := 18460702675182734783
def hullF61ll : Hull :=
  (.fork 7 (.fork 5 (.ray 18462375484154435248 4668170758933 381917803785324)
    (.ray 18463666277878743438 3659865699434 308037002542092))
    (.fork 9 (.ray 18465957268696758395 2351347476819 194184928963345)
    (.ray 18466824714873715891 1948290756584 196859093618601)))
def hullF61lr : Hull :=
  (.fork 19 (.fork 14 (.ray 18467391217591758110 1744281947413 189943090497769)
    (.ray 18467770685691006789 1632279159221 198239885209047))
    (.fork 23 (.ray 18468107944393370093 1561635244529 190107618825373)
    (.ray 18468411972307761054 1510666076517 171484893672810)))
def hullF61l := Hull.fork 11 hullF61ll hullF61lr
def hullF61rl : Hull :=
  (.fork 33 (.fork 31 (.ray 18468988918148889141 1429387351640 163982084347242)
    (.ray 18470815875411266462 1197541576714 159273749249170))
    (.fork 36 (.ray 18472832005202995597 959878871603 111951846298532)
    (.ray 18473468623493034548 888363023387 132785364203800)))
def hullF61rr : Hull :=
  (.fork 55 (.fork 45 (.ray 18474067399311351329 831319988748 111265711049364)
    (.ray 18474678496070085237 777939767300 106351645642990))
    (.fork 78 (.ray 18475046433414657526 752549111677 91569079806301)
    (.ray 18475673838713811622 719979305865 107673579402385)))
def hullF61r := Hull.fork 40 hullF61rl hullF61rr
def hullF61 := Hull.fork 28 hullF61l hullF61r
def outF61 := row (curve 8 1 startF61 hullF61) 80

def gF62 := grid Nat.mul rate 80 outF61 outF61
def startF62 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 62034966009851690628055531 + x*(0 + x*(185357852305273532768677076 + x*(16988580112599568816685467 + x*(30680047361363884273631959 + x*(1751959053565994197248151 + x*(241309246412849013256409 + x*(1879564498112597298077 + x*(79425733313895732142 + x*(0 + x*(202880828605410))))))))))
  let v := 0 + x*(108595106733998651355022583 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(152954865365945414)))))))))
  S + 17941510896140 + (a - v) / d
def hullF62 : Hull :=
  (.fork 106 (.fork 93 (.ray 18511049342881866369 7634969772849 100146374618064)
    (.ray 18512103242332455502 6925217119108 82533283291653))
    (.fork 121 (.ray 18513164994537711170 6281443617149 89938248050703)
    (.fork 139 (.ray 18514272808218648258 5697515794350 97811595776470)
    (.ray 18515471077310096181 5167870350415 68509745527383))))
def outF62 := row (curve 4 80 startF62 hullF62) 147

def gF63 := grid Nat.mul rate 147 outF62 outF62
def startF63 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 54395947691188846128335803 + x*(0 + x*(268106224528655901668870563 + x*(116723950481956703135210972 + x*(49077741799225406464082646 + x*(5606464323105256438775215 + x*(366749996937206152873836 + x*(6997740972130087600527 + x*(77366001984644136690 + x*(52828070879034921 + x*(477420044593519))))))))))
  let v := 0 + x*(39095866180513333472086621)
  S + 12866088480563 + (a - v) / d
def hullF63l : Hull :=
  (.fork 154 (.fork 101 (.ray 18568670041573910855 8956331948418 113953432729906)
    (.fork 126 (.ray 18570870113885067953 7587078113601 101952053150470)
    (.ray 18573181600878568817 6427157304285 106506220341371)))
    (.fork 188 (.ray 18575620006248350304 5444566458328 77083832977722)
    (.fork 228 (.ray 18578265168971148093 4561461029824 82315255667895)
    (.ray 18580973841337866945 3821594774506 62588422271030))))
def hullF63r : Hull :=
  (.fork 519 (.fork 392 (.ray 18583680581233074713 3201734384015 59992815706256)
    (.fork 419 (.ray 18586350590951625418 2772918407556 78056879820163)
    (.ray 18591182318479209063 2057012656629 38041364662247)))
    (.fork 642 (.ray 18593787287979559703 1742534309402 31284513145591)
    (.fork 775 (.ray 18596353434080360597 1492551826320 31194754089684)
    (.ray 18598463466849394089 1321565302437 26637163635051))))
def hullF63 := Hull.fork 273 hullF63l hullF63r
def outF63 := row (curve 4 80 startF63 hullF63) 836

def gF64 := grid Nat.mul rate 836 outF63 outF63
def startF64 (_ : ℕ) := 18679305349009544077
def hullF64ll : Hull :=
  (.fork 8 (.fork 4 (.ray 18685597801621088218 13357230408040 805846058524107)
    (.ray 18691048625988134457 7683002903972 858400882384097))
    (.fork 15 (.ray 18696733453604466541 4881788419447 857570624507132)
    (.fork 28 (.ray 18703176334421673412 3278275517191 332526609742652)
    (.ray 18712741399443930619 1949266214091 166994962694595))))
def hullF64lr : Hull :=
  (.fork 116 (.fork 74 (.ray 18719533577414413734 1368209137478 170459502131836)
    (.ray 18727229508798555156 960359457495 168200893809070))
    (.fork 175 (.ray 18735104309120974526 696829092222 86035934909475)
    (.fork 236 (.ray 18743123433846415329 516923346285 72775701998574)
    (.ray 18747586613028878010 442765964722 73066130244906))))
def hullF64l := Hull.fork 46 hullF64ll hullF64lr
def hullF64rl : Hull :=
  (.fork 495 (.fork 381 (.ray 18753342243143959638 366869144141 46525960557925)
    (.ray 18757770193200569219 321267420086 57013418712019))
    (.fork 608 (.ray 18762408614594939393 284463070361 52149870464245)
    (.fork 703 (.ray 18769139912886927227 240974044698 53441789876675)
    (.ray 18776973894962365775 197471086641 33705166438615))))
def hullF64rr : Hull :=
  (.fork 1342 (.fork 1070 (.ray 18781648752408296369 176793556301 42425933712090)
    (.ray 18788608499829627216 151430903779 25077576489701))
    (.fork 1634 (.ray 18794043906004975570 135574318591 31388046505402)
    (.fork 2161 (.ray 18801641411288884952 117416524460 22239760826145)
    (.ray 18812705950402981134 97289546326 23909428656059))))
def hullF64r := Hull.fork 894 hullF64rl hullF64rr
def hullF64 := Hull.fork 297 hullF64l hullF64r
def outF64 := row (curve 8 1 startF64 hullF64) 2228

def gF65 := grid Nat.mul rate 2228 outF64 outF64
def startF65 (_ : ℕ) := 19000543304531583439
def hullF65llll : Hull :=
  (.ray 19012574176913669493 13194233207402 1091706157048576)
def hullF65lllr : Hull :=
  (.fork 9 (.ray 19023980239713667908 6946548441258 1318500560344033)
    (.ray 19037324195366697536 3995615125022 1100039214595851))
def hullF65lll := Hull.fork 4 hullF65llll hullF65lllr
def hullF65llrl : Hull :=
  (.ray 19049371703960599599 2624476746298 666786314961126)
def hullF65llrr : Hull :=
  (.fork 53 (.ray 19063712653856460602 1649251835968 217236174216414)
    (.ray 19079319267395828150 1071377073198 172400889676254))
def hullF65llr := Hull.fork 28 hullF65llrl hullF65llrr
def hullF65ll := Hull.fork 17 hullF65lll hullF65llr
def hullF65lrll : Hull :=
  (.ray 19091394109165363034 786028898455 200479590497969)
def hullF65lrlr : Hull :=
  (.fork 190 (.ray 19104672685672376777 583093749961 178711213753765)
    (.ray 19119799318970957804 427793864031 101083795387580))
def hullF65lrl := Hull.fork 128 hullF65lrll hullF65lrlr
def hullF65lrrl : Hull :=
  (.ray 19136027602932189870 320876663077 115954143138007)
def hullF65lrrr : Hull :=
  (.fork 692 (.ray 19154420848315278879 243357885119 58294695571353)
    (.ray 19175214205293679037 184566430235 81906664142272))
def hullF65lrr := Hull.fork 462 hullF65lrrl hullF65lrrr
def hullF65lr := Hull.fork 297 hullF65lrl hullF65lrr
def hullF65l := Hull.fork 83 hullF65ll hullF65lr
def hullF65rlll : Hull :=
  (.ray 19188590692749649606 156349712294 51682841243643)
def hullF65rllr : Hull :=
  (.fork 1334 (.ray 19198439776659107669 138438311601 38714001608981)
    (.ray 19207389980825811798 125320730679 47290400443141))
def hullF65rll := Hull.fork 1073 hullF65rlll hullF65rllr
def hullF65rlrl : Hull :=
  (.ray 19219935222492424739 109743401623 43292588089177)
def hullF65rlrr : Hull :=
  (.fork 2267 (.ray 19230189268176764902 99344777608 31005035594643)
    (.ray 19245626615830184372 86039292922 34491296390454))
def hullF65rlr := Hull.fork 1924 hullF65rlrl hullF65rlrr
def hullF65rl := Hull.fork 1573 hullF65rll hullF65rlr
def hullF65rrll : Hull :=
  (.ray 19255783807461197205 78753010652 31308637542278)
def hullF65rrlr : Hull :=
  (.fork 3659 (.ray 19266862885529856004 72083770985 32648050998681)
    (.ray 19279660471324882532 65253546836 29425033534058))
def hullF65rrl := Hull.fork 3245 hullF65rrll hullF65rrlr
def hullF65rrrl : Hull :=
  (.fork 5062 (.ray 19290397203206074511 60391826374 24583548762017)
    (.ray 19306786875971912070 54068096438 24026673086094))
def hullF65rrrr : Hull :=
  (.fork 7024 (.ray 19318490827108786864 50039748807 28001458801945)
    (.ray 19340865276297137249 43819823110 21409017561731))
def hullF65rrr := Hull.fork 5677 hullF65rrrl hullF65rrrr
def hullF65rr := Hull.fork 4312 hullF65rrl hullF65rrr
def hullF65r := Hull.fork 2722 hullF65rl hullF65rr
def hullF65 := Hull.fork 924 hullF65l hullF65r
def outF65 := row (curve 9 1 startF65 hullF65) 8758

def faceF6 := curve 9 1 startF65 hullF65

mutual
  theorem hullF62_ok : hullF62.valid 4 gF62 = true := by decide +kernel
  theorem cdfF62a : segment (cdf 4 gF62) startF62 40 1 = true := by decide +kernel
  theorem cdfF62b : segment (cdf 4 gF62) startF62 40 41 = true := by decide +kernel
  theorem hullF63l_ok : hullF63l.valid 4 gF63 = true := by decide +kernel
  theorem hullF63r_ok : hullF63r.valid 4 gF63 = true := by decide +kernel
  theorem hullF63_ok : hullF63.valid 4 gF63 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF63l_ok, hullF63r_ok⟩
  theorem cdfF63a : segment (cdf 4 gF63) startF63 40 1 = true := by decide +kernel
  theorem cdfF63b : segment (cdf 4 gF63) startF63 40 41 = true := by decide +kernel
  theorem hullF64ll_ok : hullF64ll.valid 8 gF64 = true := by decide +kernel
  theorem hullF64lr_ok : hullF64lr.valid 8 gF64 = true := by decide +kernel
  theorem hullF64l_ok : hullF64l.valid 8 gF64 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF64ll_ok, hullF64lr_ok⟩
  theorem hullF64rl_ok : hullF64rl.valid 8 gF64 = true := by decide +kernel
  theorem hullF64rr_ok : hullF64rr.valid 8 gF64 = true := by decide +kernel
  theorem hullF64r_ok : hullF64r.valid 8 gF64 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF64rl_ok, hullF64rr_ok⟩
  theorem hullF64_ok : hullF64.valid 8 gF64 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF64l_ok, hullF64r_ok⟩
  theorem cdfF64 : segment (cdf 8 gF64) startF64 1 1 = true := by decide +kernel
end

mutual
  theorem hullF65llll_ok : hullF65llll.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lllr_ok : hullF65lllr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lll_ok : hullF65lll.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65llll_ok, hullF65lllr_ok⟩
  theorem hullF65llrl_ok : hullF65llrl.valid 9 gF65 = true := by decide +kernel
  theorem hullF65llrr_ok : hullF65llrr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65llr_ok : hullF65llr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65llrl_ok, hullF65llrr_ok⟩
  theorem hullF65ll_ok : hullF65ll.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65lll_ok, hullF65llr_ok⟩
  theorem hullF65lrll_ok : hullF65lrll.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lrlr_ok : hullF65lrlr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lrl_ok : hullF65lrl.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65lrll_ok, hullF65lrlr_ok⟩
  theorem hullF65lrrl_ok : hullF65lrrl.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lrrr_ok : hullF65lrrr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65lrr_ok : hullF65lrr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65lrrl_ok, hullF65lrrr_ok⟩
  theorem hullF65lr_ok : hullF65lr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65lrl_ok, hullF65lrr_ok⟩
  theorem hullF65l_ok : hullF65l.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65ll_ok, hullF65lr_ok⟩
  theorem hullF65rlll_ok : hullF65rlll.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rllr_ok : hullF65rllr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rll_ok : hullF65rll.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rlll_ok, hullF65rllr_ok⟩
  theorem hullF65rlrl_ok : hullF65rlrl.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rlrr_ok : hullF65rlrr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rlr_ok : hullF65rlr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rlrl_ok, hullF65rlrr_ok⟩
  theorem hullF65rl_ok : hullF65rl.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rll_ok, hullF65rlr_ok⟩
  theorem hullF65rrll_ok : hullF65rrll.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rrlr_ok : hullF65rrlr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rrl_ok : hullF65rrl.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rrll_ok, hullF65rrlr_ok⟩
  theorem hullF65rrrl_ok : hullF65rrrl.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rrrr_ok : hullF65rrrr.valid 9 gF65 = true := by decide +kernel
  theorem hullF65rrr_ok : hullF65rrr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rrrl_ok, hullF65rrrr_ok⟩
  theorem hullF65rr_ok : hullF65rr.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rrl_ok, hullF65rrr_ok⟩
  theorem hullF65r_ok : hullF65r.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65rl_ok, hullF65rr_ok⟩
  theorem hullF65_ok : hullF65.valid 9 gF65 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF65l_ok, hullF65r_ok⟩
  theorem cdfF65 : segment (cdf 9 gF65) startF65 1 1 = true := by decide +kernel
end

mutual
  theorem monoF6a : segment faceF6 (later faceF6) 3000 1 = true := by decide +kernel
  theorem monoF6b : segment faceF6 (later faceF6) 3000 3001 = true := by decide +kernel
  theorem monoF6c : segment faceF6 (later faceF6) 2757 6001 = true := by decide +kernel
end

end
end Next60.Cost.Fraction
