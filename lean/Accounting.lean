import Model
namespace Budget
open Dyadic
set_option linter.unusedVariables false
set_option maxHeartbeats 420000
variable {N T G R O x a y b h e q v j w : Int}

theorem floorProduct (s : Scale N T G R O)
    (i : Input N G R x a) (k : Input N G R y b) (hi : 2*(R*R) < x*y) :
    2*((R-G)*(R-G)) ≤ (x+a)*(y+b) := by
  have z := s.sizes
  have f {x a} (i : Input N G R x a) : (R-G)*x ≤ R*(x+a) := by
    have := Int.mul_le_mul_of_nonneg_left i.lo (Int.le_of_lt s.pg.pos)
    have j := i.low; have := bounds a
    have m := Int.mul_le_mul_of_nonneg_left (show -G ≤ a by omega) (Int.le_of_lt s.pu.pos)
    rw [Int.mul_neg,Int.mul_comm R G] at m
    rw [Int.sub_mul,Int.mul_add]; omega
  have u := Int.mul_le_mul (f i) (f k)
    (Int.mul_nonneg (by omega) (Int.le_trans (Int.le_of_lt s.pu.pos) k.lo))
    (Int.mul_nonneg (by omega) (by have := i.sum; omega))
  have p := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi)
    (Int.mul_nonneg (show 0 ≤ R-G by omega) (show 0 ≤ R-G by omega))
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos s.pu.pos s.pu.pos)
  rw [Int.mul_assoc, Int.mul_left_comm x,Int.mul_assoc R,Int.mul_left_comm (x+a)] at u
  rw [Int.mul_left_comm _ 2,Int.mul_assoc,Int.mul_assoc] at p
  rw [Int.mul_assoc 2,Int.mul_assoc (R-G),Int.mul_comm ((x+a)*(y+b)),Int.mul_assoc R]
  omega

-- The exact argument of the j rounding and the preceding errors.
def mid (N : Int) (t : Bool) (x a y b : Int) :=
  if t then a*y+rn N (x*b+rn N (a*b)) else rn N (x*b)+rn N (a*y)

theorem absProd (a b : Int) : mag (a*b) = mag a*mag b := by
  rcases (bounds b).2.2.2 with f|f
  · rw [f]; exact magMul a (by have := bounds b; omega)
  · rw [f,←magMul a (by have := bounds b; omega : 0 ≤ -b),Int.mul_neg]
    unfold mag; omega

theorem halfPow {u : Int} (p : Pow u) (l : 2 ≤ u) : ∃ d, Pow d ∧ u = 2*d := by
  obtain ⟨j,e⟩ := p
  cases j with
  | zero => simp at e;omega
  | succ j =>
    refine ⟨radix j,pow_radix _,?_⟩
    rw [e,Nat.pow_succ];unfold radix;omega

theorem cross (s : Scale N T G R O) (i : Input N G R x a)
    (k : Input N G R y b) :
    mag (x*b) ≤ x*G ∧ mag (rn N (x*b)) ≤ x*G ∧
    mag (rn N (x*b)-x*b) ≤ G*G ∧
    (2*mag (rn N (x*b)) < G*R →
      4*mag (rn N (x*b)-x*b) ≤ G*G ∧ 2*mag (a*b) ≤ G*G) := by
  have c := liftScale s
  have z := s.sizes; have l := i.lo; have u := i.hi
  have xp : 0 ≤ x := by omega
  have f := Int.mul_le_mul_of_nonneg_right (show x ≤ 2*R by omega) (Int.le_of_lt s.pg.pos)
  rw [Int.mul_assoc,Int.mul_comm R G] at f
  have h : mag (x*b)=x*mag b := by rw [Int.mul_comm,magMul b xp,Int.mul_comm]
  have h' := Int.mul_le_mul_of_nonneg_left k.low xp
  have xw := rounded s.n (x+a); rw [i.valid] at xw
  refine ⟨by omega,?_,?_,?_⟩
  · rw [mag_rn s.n]; exact rn_le s.n (shifted s.pg xw) (by omega)
  · have := (bound s.n c.pg.twice (scale_mul 2 c.gu) (x:=x*b) (by omega)).1
    unfold mag at *; omega
  intro t
  have cz := c.sizes
  have hh : Word N (G*R/2) := by
    obtain ⟨d,hd⟩ := c.du
    have dd : G*R/2=G*G*(4*d) := by rw [hd,Int.mul_assoc,Int.mul_left_comm (G*G) 4]; omega
    exact ⟨_,c.pg,⟨_,dd⟩,by rw [c.gu]; unfold mag; omega⟩
  have hb : mag (x*b) ≤ G*R/2 := by
    rw [mag_rn s.n] at t
    apply Int.le_of_not_gt; intro ht
    have := le_rn s.n hh (Int.le_of_lt ht)
    obtain ⟨d,hd⟩ := c.du; rw [Int.mul_assoc] at hd; omega
  have bb : 2*mag b ≤ G := by
    have m := Int.mul_le_mul_of_nonneg_right l (bounds b).1
    apply Int.le_of_mul_le_mul_left _ s.pu.pos
    rw [Int.mul_left_comm,Int.mul_comm R G]; omega
  constructor
  · have := (bound s.n c.pg c.gu (x:=x*b) (by omega)).1
    obtain ⟨d,pd,ee⟩ := halfPow c.pg (by omega)
    have t : N*(G*G)=G*R := c.gu
    rw [ee,Int.mul_left_comm] at t
    have := error s.n pd (x:=x*b) (by omega)
    unfold mag at *; omega
  · have m := Int.mul_le_mul i.low bb (by have := bounds b; omega) (by omega)
    rw [Int.mul_left_comm] at m
    rw [absProd]; omega

structure Pre (N T G R x a y b : Int) (t : Bool) (m : Int) : Prop where
  exactMid : m=mid N t x a y b
  limit : mag m ≤ 4*(G*R)
  smaller : x*y ≤ 2*(R*R) → mag m ≤ 3*(G*R)
  first : t=false → mag (m-x*b-a*y-a*b) ≤ 3*(G*G) ∧
    (x=R ∨ y=R → mag (m-x*b-a*y-a*b) ≤ 2*(G*G)) ∧
    (mag (m-x*b-a*y-a*b) ≤ 2*(G*G) ∨ G*G ∣ m)
  third : t=true → 2*mag (m-x*b-a*y-a*b) ≤ 2*(G*G)+T*G

theorem before (s : Scale N T G R O) (i : Input N G R x a)
    (k : Input N G R y b) (t : Bool) : Pre N T G R x a y b t (mid N t x a y b) := by
  have c := liftScale s
  have z := s.sizes; have cz := c.sizes
  have xl := i.lo; have yl := k.lo; have xh := i.hi; have yh := k.hi
  have g := Int.le_of_lt s.pg.pos
  have xg := Int.mul_le_mul_of_nonneg_right xh g
  have yg := Int.mul_le_mul_of_nonneg_right yh g
  rw [Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2 G,Int.mul_comm R G] at xg yg
  have sm (hi : x*y ≤ 2*(R*R)) : x*G+y*G ≤ 3*(G*R)-2*(G*G) ∨ x=R ∨ y=R := by
    by_cases b' : x=R ∨ y=R
    · exact .inr b'
    have strict : x+y < 3*R := by
      have f := Int.mul_pos (show 0 < x-R by omega) (show 0 < y-R by omega)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm R y] at f
      apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt s.pu.pos)
      rw [Int.add_mul,Int.mul_assoc]; omega
    have dv := Int.dvd_sub (dm (dc (by decide : (2:Int) ∣ 8) s.du) 3) (Int.dvd_add i.gr k.gr)
    have := Int.le_of_dvd (show 0 < 3*R-(x+y) by omega) dv
    have f := Int.mul_le_mul_of_nonneg_right (show x+y ≤ 3*R-2*G by omega) g
    rw [Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.mul_assoc 2,Int.mul_comm R G] at f
    omega
  have small (hi : x*y ≤ 2*(R*R)) : x*G+y*G ≤ 3*(G*R)-2*(G*G) := by
    rcases sm hi with l|l|l
    · exact l
    · rw [l,Int.mul_comm R G]; omega
    · rw [l,Int.mul_comm R G]; omega
  obtain ⟨xb,qx,qe,qa⟩ := cross s i k
  have cp := cross s k i
  rw [Int.mul_comm y a, Int.mul_comm b a] at cp
  obtain ⟨ay,vy,ve,va⟩ := cp
  have ab : mag (a*b) ≤ G*G := by rw [absProd]; exact Int.mul_le_mul i.low k.low (bounds b).1 g
  have := Int.mul_pos s.pg.pos s.pg.pos
  have := (bounds (x*b)).2.1; have := (bounds (x*b)).2.2.1
  have := (bounds (a*y)).2.1; have := (bounds (a*y)).2.2.1
  have := (bounds (rn N (x*b))).2.1; have := (bounds (rn N (x*b))).2.2.1
  have := (bounds (rn N (a*y))).2.1; have := (bounds (rn N (a*y))).2.2.1
  have := (bounds (rn N (x*b)-x*b)).2.1; have := (bounds (rn N (x*b)-x*b)).2.2.1
  have := (bounds (rn N (a*y)-a*y)).2.1; have := (bounds (rn N (a*y)-a*y)).2.2.1
  have := (bounds (a*b)).2.1; have := (bounds (a*b)).2.2.1
  cases t
  ·
    have h : mid N false x a y b = rn N (x*b)+rn N (a*y) := rfl
    refine ⟨rfl,?_,?_,fun _ => ⟨?_,?_,?_⟩,by simp⟩ <;> rw [h]
    · unfold mag; omega
    · intro hi; have := small hi; unfold mag; omega
    · unfold mag; omega
    · rintro (l|l)
      · have eq : rn N (x*b)=x*b := by rw [l,Int.mul_comm]; exact (shifted s.pu k.fmt).fix s.n
        rw [eq]; unfold mag; omega
      · have eq : rn N (a*y)=a*y := by rw [l]; exact (shifted s.pu i.fmt).fix s.n
        rw [eq]; unfold mag; omega
    · by_cases u : 2*mag (rn N (x*b)) < G*R
      · left; have := qa u; unfold mag; omega
      by_cases l : 2*mag (rn N (a*y)) < G*R
      · left; have := va l; unfold mag; omega
      exact .inr (Int.dvd_add ((rounded s.n _).grid s.n c.pg (by rw [c.gu]; omega))
        ((rounded s.n _).grid s.n c.pg (by rw [c.gu]; omega)))
  · have rb := bound s.n c.pt c.tg ab
    have := (bounds (rn N (a*b))).2.1; have := (bounds (rn N (a*b))).2.2.1
    have qb := (bound s.n c.pg.twice (scale_mul 2 c.gu) (x:=x*b+rn N (a*b))
      (by unfold mag; omega)).1
    have := (bounds (x*b+rn N (a*b)-rn N (x*b+rn N (a*b)))).2.1
    have := (bounds (x*b+rn N (a*b)-rn N (x*b+rn N (a*b)))).2.2.1
    have := (bounds (a*b-rn N (a*b))).2.1; have := (bounds (a*b-rn N (a*b))).2.2.1
    have h : mid N true x a y b = a*y+rn N (x*b+rn N (a*b)) := rfl
    refine ⟨rfl,?_,?_,by simp,fun _ => ?_⟩ <;> rw [h]
    · unfold mag; omega
    · intro hi; have := small hi; unfold mag; omega
    · unfold mag; omega
end Budget
