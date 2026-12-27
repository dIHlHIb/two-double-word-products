import Unique
namespace Budget
open Dyadic
set_option maxHeartbeats 1000000
variable {N T G R O x a y b e m j w q v : Int}

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
 
theorem remBound (s : Scale N T G R O) (z : Size T G R)
    (i : Input N G R x a) (k : Input N G R y b) (xl : R+2*G ≤ x) (yl : R+2*G ≤ y)
    (sum : x+y ≤ 2*R+12*G) (res : e=x*y-rn N (x*y)) :
    e = (x-R)*(y-R) ∧ 0 < e ∧ e ≤ 36*(G*G) := by
  have rg := z.rg; have gg := z.gg; have gt := z.gt; have tt := z.tt; have rr := z.rr
  have xp := s.pg.pos
  have diff : 0 < (x-R)*(y-R) := Int.mul_pos (by omega) (by omega)
  have up : (x-R)*(y-R) ≤ 36*(G*G) := by
    have sq : 0 ≤ (x-y)*(x-y) := square _
    have t := Int.mul_le_mul (show x+y-2*R ≤ 12*G by omega)
      (show x+y-2*R ≤ 12*G by omega) (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,
      Int.mul_left_comm x 2,Int.mul_left_comm y 2,Int.mul_left_comm R 2,Int.mul_left_comm G 12,
      Int.mul_comm R x,Int.mul_comm R y,Int.mul_comm x y] at sq t ⊢
    omega
  have l := Int.mul_le_mul i.lo k.lo (Int.le_of_lt s.pu.pos) (by have := s.pu.pos; omega)
  have u := Int.mul_le_mul_of_nonneg_left sum (Int.le_of_lt s.pu.pos)
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm R 2,Int.mul_left_comm R 12,Int.mul_comm R G] at u
  have c := liftScale s
  have grid : 2*(G*R) ∣ x*R+R*y-R*R := by
    rw [Int.mul_comm R y,←Int.mul_assoc]
    exact Int.dvd_sub (Int.dvd_add (factor i.gr) (factor k.gr))
      (factor (dc (by decide : (2:Int) ∣ 8) s.du))
  have h : x*y-(x*R+R*y-R*R) = (x-R)*(y-R) := by rw [Int.sub_mul x R,Int.mul_sub,Int.mul_sub]; omega
  rw [Int.mul_comm R x] at u
  rw [bin s.n c.pu.twice (scale_mul 2 c.uo) (by omega) (by omega) grid (.inl (by omega)),h] at res
  omega

structure Hot (T G R x a y b q j v : Int) : Prop where
  bounds : R+2*G ≤ x ∧ R+2*G ≤ y ∧ x+y ≤ 2*R+8*G
  lows : G-31*T ≤ a ∧ a ≤ G ∧ G-7*T ≤ b ∧ b ≤ G
  cross : G*R ≤ q ∧ 2*(G*G) ∣ q ∧ mag (q-(x*b+v)) ≤ G*G ∧
    3*(G*G) < 4*mag (q-(x*b+v))
  next : 2*(G*R) - (x-R)*(y-R) < j ∧ j < 2*(G*R) ∧ 2*(G*G) ∣ j ∧
    mag (j-(a*y+q)) ≤ G*G ∧ 3*(G*G) < 4*mag (j-(a*y+q))
  tiny : v ≤ G*G ∧ 2*mag (v-a*b) ≤ G*T

theorem hot (s : Scale N T G R O) (n : 256 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b) (hit : Hit N T G R true x a y b)
    (r : Trace N G R x a y b e m j w true)
    (hv : v = rn N (a*b)) (hq : q = rn N (x*b+v)) : Hot T G R x a y b q j v := by
  have z := size s n
  obtain ⟨hi,xl,yl,sum,psum,large⟩ := localize s n i k hit
  have d := Int.dvd_add i.gr k.gr
  have evenSum (l : Int) (h : x+y < R+l*(2*G)+ (R+2*G)) :
      x+y+2*G ≤ R+l*(2*G)+(R+2*G) :=
    advance d (Int.dvd_add (highDvd s l) (by simpa using highDvd s 1)) h
  have p := s.pg.pos
  have u := evenSum 6 (by omega)
  obtain ⟨res,ep,eb⟩ := remBound s z i k xl yl (by omega) r.residual
  obtain ⟨tp,g,rr,rt,tt,gt,gg,rg,_⟩ := z
  have c := liftScale s
  have ab : mag (a*b) ≤ G*G := by
    rw [absProd]; exact Int.mul_le_mul i.low k.low (bounds b).1 (Int.le_of_lt p)
  have vv := bound s.n c.pt c.tg ab
  rw [←hv,Int.mul_comm T G] at vv
  have xp := Int.mul_le_mul_of_nonneg_right (show x ≤ R+10*G by omega) (Int.le_of_lt p)
  have yp := Int.mul_le_mul_of_nonneg_right (show y ≤ R+10*G by omega) (Int.le_of_lt p)
  rw [Int.add_mul,Int.mul_assoc 10,Int.mul_comm R G] at xp yp
  have xb := (cross s i k).1
  have ay := (cross s k i).1
  rw [Int.mul_comm y a] at ay
  have qq := (bound s.n c.pg.twice (scale_mul 2 c.gu) (x:=x*b+v) (by unfold mag at xb vv ⊢;omega)).1
  rw [←hq] at qq
  change 19*(G*G) < 5*err N true x a y b at large
  rw [r.exactErr] at large
  have midEq : m=a*y+q := by rw [hq,hv]; exact r.midEq
  have jb := r.jb; have wb := r.wb
  have small : mag j < 2*(G*R) := by
    apply Int.lt_of_not_ge; intro h; have := r.large h; unfold mag at large qq vv jb; omega
  have jc := r.smallJ small
  have high : 2*(G*R) < mag (e+j) := by
    apply Int.lt_of_not_ge; intro h; have := r.smallW h; unfold mag at large qq vv jc this; omega
  have qcost : 3*(G*G) < 4*mag (q-(x*b+v)) := by unfold mag at large vv jc wb ⊢; omega
  have jcost : 3*(G*G) < 4*mag (j-(a*y+q)) := by unfold mag at large vv qq wb ⊢; omega
  have ⟨qc,ql,qd⟩ := nearest s hq.symm qcost
  have js : 2*(G*R)-e < j ∧ j < 2*(G*R) := by unfold mag at small high; omega
  have lx : G*R-50*(G*G) ≤ x*b ∧ G*R-50*(G*G) ≤ a*y ∧ G*R ≤ q ∧
      G*R < x*b+v := by unfold mag at qc ql qq jc xb ay vv; omega
  have la : G-60*T ≤ a := by
    apply Int.le_of_mul_le_mul_right _ (show 0 < y by omega)
    have := Int.mul_le_mul_of_nonneg_right yl (Int.le_of_lt s.pt.pos)
    rw [Int.add_mul,rt,Int.mul_assoc] at this
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm G y,Int.mul_comm T y]; omega
  have lb : G-11*T ≤ b := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < x by omega)
    have := Int.mul_le_mul_of_nonneg_right xl (Int.le_of_lt s.pt.pos)
    rw [Int.add_mul,rt,Int.mul_assoc] at this
    rw [Int.mul_sub,Int.mul_left_comm]; unfold mag at vv; omega
  have us := evenSum 4 (by omega)
  have sharp : e ≤ 16*(G*G) := by
    rw [res]
    have sq := square (x-y)
    have t := Int.mul_le_mul (show x+y-2*R ≤ 8*G by omega)
      (show x+y-2*R ≤ 8*G by omega) (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_assoc,
      Int.mul_left_comm x 2,Int.mul_left_comm y 2,Int.mul_left_comm R 2,Int.mul_left_comm G 8,
      Int.mul_comm R x,Int.mul_comm R y,Int.mul_comm x y] at sq t ⊢
    omega
  have xp' := Int.mul_le_mul_of_nonneg_right (show x ≤ R+6*G by omega) (Int.le_of_lt p)
  have yp' := Int.mul_le_mul_of_nonneg_right (show y ≤ R+6*G by omega) (Int.le_of_lt p)
  rw [Int.add_mul,Int.mul_assoc 6,Int.mul_comm R G] at xp' yp'
  have al := i.low; have bl := k.low
  have jd := (show Word N j by rw [r.stepJ]; exact rounded s.n _).grid s.n c.pg.twice
    (by rw [scale_mul 2 c.gu]; unfold mag; omega)
  refine ⟨⟨xl,yl,by omega⟩,⟨?_,by unfold mag at al;omega,?_,by unfold mag at bl;omega⟩,
    ⟨lx.2.2.1,qd,by unfold mag at qq ⊢;omega,qcost⟩,
    ⟨by omega,js.2,jd,by rw [←midEq];exact jc,jcost⟩,by unfold mag at vv ⊢; omega⟩
  · apply Int.le_of_mul_le_mul_right _ (show 0 < y by omega)
    have := Int.mul_le_mul_of_nonneg_right yl (Int.le_of_lt s.pt.pos)
    rw [Int.add_mul,rt,Int.mul_assoc] at this
    rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm G y,Int.mul_comm T y]
    unfold mag at qq jc xb vv; omega
  · apply Int.le_of_mul_le_mul_left _ (show 0 < x by omega)
    have := Int.mul_le_mul_of_nonneg_right xl (Int.le_of_lt s.pt.pos)
    rw [Int.add_mul,rt,Int.mul_assoc] at this
    rw [Int.mul_sub,Int.mul_left_comm]; unfold mag at vv; omega
#print axioms hot
end Budget
