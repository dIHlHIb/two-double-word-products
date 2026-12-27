import Trace
namespace Budget
open Dyadic
set_option maxHeartbeats 1000000
variable {N T G R O x a y b e m j w q v : Int}

theorem heavy (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b)
    (r : Trace N G R x a y b e m j w false)
    (hit : 24*(G*G) < 5*err N false x a y b)
    (hq : q = rn N (x*b)) (hv : v = rn N (a*y)) :
    3*(G*G) < 4*mag (q-x*b) ∧ 3*(G*G) < 4*mag (v-a*y) ∧
    mag (j-m)+mag (w-e-j) ≤ 2*(G*G) ∧ 2*(G*R) < mag m := by
  have c := liftScale s
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have rg := z.rg
  have mm : m=q+v := by rw [hq,hv]; exact r.midEq
  have a1 := cross s i k
  have a2 := cross s k i
  rw [Int.mul_comm y a,Int.mul_comm b a] at a2
  rw [←hq] at a1
  rw [←hv] at a2
  have ab : mag (a*b) ≤ G*G := by
    rw [absProd]; exact Int.mul_le_mul i.low k.low (bounds b).1 (Int.le_of_lt s.pg.pos)
  have acc : err N false x a y b ≤ mag (a*b)+mag (q-x*b)+mag (v-a*y)+
      (mag (j-m)+mag (w-e-j)) := by rw [r.exactErr]; unfold mag; omega
  have bill := r.bill
  have grid {u : Int} (ww : Word N u) (bd : G*R ≤ 2*mag u) : G*G ∣ u :=
    ww.grid s.n c.pg (by rw [c.gu]; omega)
  have lowQ : G*R ≤ 2*mag q := by
    apply Int.le_of_not_gt; intro h; have := a1.2.2.2 h; omega
  have lowV : G*R ≤ 2*mag v := by
    apply Int.le_of_not_gt; intro h; have := a2.2.2.2 h; omega
  have cost := r.integral (by rw [mm]; exact Int.dvd_add (grid (by rw [hq]; exact rounded s.n _) lowQ) (grid (by rw [hv]; exact rounded s.n _) lowV))
  have bq : 3*(G*G) < 4*mag (q-x*b) := by omega
  have bv : 3*(G*G) < 4*mag (v-a*y) := by omega
  refine ⟨bq,bv,cost,?_⟩
  have dq := (nearest s hq.symm bq).2.2
  have dv := (nearest s hv.symm bv).2.2
  apply Int.lt_of_not_ge; intro sm
  have word : Word N m := ⟨_,c.pg.twice,mm.symm ▸ Int.dvd_add dq dv,
    by rw [scale_mul 2 c.gu]; omega⟩
  have je := r.stepJ.trans (word.fix s.n)
  by_cases lo : mag m ≤ G*R
  · have eb := r.eb
    have := r.smallW (by unfold mag at *; omega)
    have : mag (j-m) = 0 := by rw [je,Int.sub_self]; rfl
    omega
  have opp : mag m ≤ G*R ∨ 2*(G*R) ≤ mag m := by
    have ql := (nearest s hq.symm bq).2.1
    have vl := (nearest s hv.symm bv).2.1
    have qx := Int.mul_le_mul_of_nonneg_right i.hi (Int.le_of_lt s.pg.pos)
    have vy := Int.mul_le_mul_of_nonneg_right k.hi (Int.le_of_lt s.pg.pos)
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G,Int.mul_comm R G] at qx vy
    have := a1.2.1; have := a2.2.1
    unfold mag at *; omega
  have we := r.large (by rw [je]; omega)
  rw [we,je] at acc
  simp only [Int.sub_self,show e+m-e-m=0 by omega,show mag 0 = 0 by rfl] at acc
  omega

theorem down (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b)
    (xl : R+2*G ≤ x) (xu : x ≤ R+11*G)
    (hq : q = rn N (x*b)) (big : 3*(G*G) < 4*mag (q-x*b)) :
    T ≤ G-mag b ∧ G-mag b ≤ 11*T ∧
    mag q = x*G-R*(G-mag b)-G*G ∧
    mag q + (G*G-(x-R)*T) ≥ x*mag b ∧
    mag q ≤ x*mag b ∧ ((0 < b ∧ 0 < q) ∨ (b < 0 ∧ q < 0)) := by
  have ⟨h,ql,dq⟩ := nearest s hq.symm big
  have qe := (cross s i k).2.2.1
  rw [←hq] at qe
  obtain ⟨tp,g,r,rt,tt,gt,gg,rg,rr⟩ := z
  have xp : 0 ≤ x := by omega
  have ab : mag (x*b) = x*mag b := by rw [absProd,show mag x = x by unfold mag; omega]
  rw [ab] at h
  have bl : G-mag b ≤ 11*T := by
    have w := Int.mul_le_mul_of_nonneg_right xu (bounds b).1
    have j := Int.mul_le_mul_of_nonneg_left k.low (by omega : 0 ≤ 11*G)
    rw [Int.add_mul,Int.mul_assoc] at w; rw [Int.mul_assoc,Int.mul_assoc 11 G G] at j
    apply Int.le_of_mul_le_mul_left _ s.pu.pos
    rw [Int.mul_sub,Int.mul_left_comm R 11,rt,Int.mul_comm R G]; omega
  have dv := absD (k.fmt.grid s.n s.pt (by rw [s.tg]; omega))
  have bu := k.low
  have nz : 0 < G-mag b := by
    have w := rounded s.n (x+a)
    rw [i.valid] at w
    by_cases eq : mag b = G
    · have f : Word N (x*b) := by
        rcases (bounds b).2.2.2 with h|h
        · rw [show b=G by omega]; exact shifted s.pg w
        rw [show b= -G by omega,Int.mul_neg]; exact (shifted s.pg w).neg
      rw [hq,f.fix s.n,Int.sub_self,show mag 0=0 by rfl] at big; omega
    omega
  have dt := Int.dvd_sub (base s.dg) dv
  have dl := Int.le_of_dvd nz dt
  have low := Int.mul_le_mul_of_nonneg_left dl (show 0 ≤ x-R by omega)
  have sm := Int.mul_le_mul (show x-R ≤ 11*G by omega) bl (by omega) (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm G 11] at sm
  have pos := Int.mul_pos (show 0 < x-R by omega) nz
  have signs : (0 < b ∧ 0 < q) ∨ (b < 0 ∧ q < 0) := by
    by_cases l : 0 < b
    · have := Int.mul_pos (show 0 < x by omega) l
      unfold mag at *; omega
    have := Int.mul_le_mul_of_nonneg_left (show b ≤ 0 by omega) xp
    rw [Int.mul_zero] at this
    unfold mag at *; omega
  have id : mag (mag q-x*mag b) = mag (q-x*b) := by
    rcases signs with s'|s'
    · rw [show mag b=b by unfold mag; omega,show mag q=q by unfold mag; omega]
    rw [show mag b= -b by unfold mag; omega,show mag q= -q by unfold mag; omega,Int.mul_neg]
    unfold mag; omega
  have eq : x*G-R*(G-mag b)-(x-R)*(G-mag b) = x*mag b := by
    rw [Int.sub_mul,Int.mul_sub x]; omega
  have e := direction (by omega : 0 < G*G) (coarseGrid s i dt) (absD (base dq))
    (d := (x-R)*(G-mag b)) (by rw [eq,id]; exact qe) (by rw [eq,id]; exact big) ⟨pos,by omega⟩
  exact ⟨dl,bl,e,by omega,by omega,signs⟩
