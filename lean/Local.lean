import Thresholds
namespace Budget.Earlier
open Dyadic
set_option maxHeartbeats 700000
set_option linter.unusedVariables false
variable {N T G R O x a y b h e q v m j w : Int} {t : Bool}

def Hit (t : Bool) (N T G R x a y b : Int) :=
  lossAt t G T*((x+a)*(y+b)) ≤ prodAt t R G T*err N t x a y b

structure Close (t : Bool) (N T G R x a y b : Int) : Prop where
  xl : R+2*G ≤ x
  yl : R+2*G ≤ y
  sm : x*y ≤ 2*(R*R)
  price : line t G T < err N t x a y b
  cap : (x+a)*(y+b) < R*R+(if t then 11 else 10)*(G*R)
  pair : x+y ≤ 2*R+(if t then 12 else 10)*G

theorem smallPrice (z : Large T G R) (t : Bool) {P E : Int}
    (pp : 0 < P) (hit : lossAt t G T*P ≤ prodAt t R G T*E) :
    line t G T*P < E*(R*R) := by
  have ⟨dp,_,_,q⟩ := prices z t
  have := Int.mul_lt_mul_of_pos_right q pp
  have r := Int.mul_le_mul_of_nonneg_right hit (Int.le_of_lt (Int.mul_pos
    (show 0 < R by have := z.tg;have := z.tp;have := z.gr;omega) (show 0 < R by have := z.tg;have := z.tp;have := z.gr;omega)))
  rw [Int.mul_right_comm (lossAt t G T),Int.mul_assoc] at this
  rw [Int.mul_assoc (prodAt t R G T)] at r
  exact Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le this r) (Int.le_of_lt dp)

theorem lowerE (z : Large T G R) (t : Bool) {P E : Int}
    (d : line t G T*P < E*(R*R)) (f : 99*(R*R) ≤ 100*P) :
    (if t then 370 else 470)*(G*G) < 100*E := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := z
  have g := (prices z t).2.2.1
  have u := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt g)
  rw [Int.mul_left_comm,Int.mul_left_comm (line t G T) 100] at u
  have v : (if t then 370 else 470)*(G*G) ≤ 99*line t G T := by
    cases t <;> simp only [line,Bool.false_eq_true,↓reduceIte] <;> omega
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt (show 0 < R*R by omega))
  apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right v (by omega))
  rw [Int.mul_assoc,Int.mul_assoc];omega

theorem priceCap (z : Large T G R) (t : Bool) {P E : Int}
    (d : line t G T*P < E*(R*R))
    (b : if t then 2*E ≤ 8*(G*G)+T*G else E ≤ 5*(G*G)) :
    P < R*R+(if t then 11 else 10)*(G*R) := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,uv⟩ := z
  have := Int.mul_pos z.gt (show 0 < G*R by omega)
  have a := Int.mul_le_mul_of_nonneg_right z.sd (show 0 ≤ G*R by omega)
  rw [Int.mul_assoc] at a
  have g := (prices z t).2.2.1
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt g)
  apply Int.lt_of_lt_of_le d
  cases t
  · have r := Int.mul_le_mul_of_nonneg_right (show E ≤ 5*(G*G) from b) (show 0 ≤ R*R by omega)
    rw [Int.mul_assoc] at r
    simp only [line,Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.sub_mul,
      Int.mul_assoc 5, Int.mul_assoc 48,Int.mul_left_comm (G*G) 10, Int.mul_left_comm (G*T) 10,uv]
    omega
  · have r := Int.mul_le_mul_of_nonneg_right (show 2*E ≤ 8*(G*G)+T*G from b) (show 0 ≤ R*R by omega)
    rw [Int.mul_assoc,Int.add_mul,Int.mul_assoc 8,Int.mul_comm T G,uv] at r
    simp only [line,↓reduceIte,Int.mul_add,Int.sub_mul,
      Int.mul_assoc 4, Int.mul_assoc 39,Int.mul_left_comm (G*G) 11, Int.mul_left_comm (G*T) 11,uv]
    omega

theorem localize (s : Scale N T G R O) (z : Large T G R)
    (i : Input N G R x a) (k : Input N G R y b) (hit : Hit t N T G R x a y b) :
    Close t N T G R x a y b := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := z
  have := i.low;have := k.low;have := i.lo;have := k.lo
  have := bounds a;have := bounds b
  have pl : 99*(R*R) ≤ 100*((R-G)*(R-G)) := by
    rw [Int.sub_mul,Int.mul_sub R,Int.mul_sub G,Int.mul_comm R G];omega
  have r := Int.mul_le_mul (show R-G ≤ x+a by omega) (show R-G ≤ y+b by omega) (by omega) (by omega)
  have d := smallPrice z t (by omega : 0 < (x+a)*(y+b)) hit
  have e := lowerE z t d (by omega)
  have c := costs s i k t
  have m : ¬(x=R ∨ y=R) := by
    intro f;have := c.2.1 f
    rw [Int.mul_comm T G] at this
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at this e <;> omega
  have sm : x*y ≤ 2*(R*R) := by
    apply Int.le_of_not_gt;intro f
    have h := floorProduct s i k f
    have ub : 2*((if t then 370 else 470)*(G*G)) < 100*err N t x a y b := by
      have g := (prices z t).2.2.1
      have ll := Int.mul_le_mul_of_nonneg_left (show 2*(99*(R*R)) ≤ 100*((x+a)*(y+b)) by omega) (Int.le_of_lt g)
      rw [Int.mul_left_comm,Int.mul_left_comm (line t G T) 99, Int.mul_left_comm (line t G T) 100] at ll
      have v : (if t then 370 else 470)*(G*G) ≤ 99*line t G T := by
        cases t <;> simp only [line,Bool.false_eq_true,↓reduceIte] <;> omega
      apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt (show 0 < R*R by omega))
      rw [Int.mul_assoc,Int.mul_assoc 100]
      have := Int.mul_le_mul_of_nonneg_right v (show 0 ≤ R*R by omega)
      rw [Int.mul_assoc 99] at this
      omega
    have j := c.1;rw [Int.mul_comm T G] at j
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at j ub <;> omega
  have := i.gap;have := k.gap
  have cap := priceCap z t d (c.2.2 sm)
  have g := Int.mul_nonneg (show 0 ≤ x+a-R by omega) (show 0 ≤ y+b-R by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm R (y+b)] at g
  have la : R*R ≤ (x+a)*(y+b) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine ⟨by omega,by omega,sm,?_,cap,?_⟩
  · have w := Int.mul_le_mul_of_nonneg_left la (Int.le_of_lt (prices z t).2.2.1)
    exact Int.lt_of_mul_lt_mul_right (Int.lt_of_le_of_lt w d) (by omega)
  · have dk := dc (by decide : (2:Int) ∣ 8) s.du
    have ff := Int.mul_le_mul_of_nonneg_right (show x+y-2*G ≤ x+a+(y+b) by omega) (show 0 ≤ R by omega)
    rw [Int.sub_mul,Int.add_mul (x+a),Int.mul_assoc 2] at ff
    have bd : x+y < 2*R+((if t then 11 else 10)+2)*G := by
      apply Int.lt_of_mul_lt_mul_right _ (show 0 ≤ R by omega)
      rw [Int.add_mul (2*R) _ R,Int.mul_assoc 2,Int.mul_assoc _ G,Int.add_mul _ 2]
      cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at cap ⊢ <;> omega
    have hg := Int.dvd_add i.gr k.gr
    have f := Int.dvd_add (dm dk 2) (mult (by decide : (2:Int) ∣ 12) G)
    cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at bd ⊢
    · have := Int.le_of_dvd (show 0 < 2*R+12*G-(x+y) by omega) (Int.dvd_sub f hg);omega
    · by_cases w : x+y ≤ 2*R+12*G
      · exact w
      have := Int.le_of_dvd (show 0 < x+y-(2*R+12*G) by omega) (Int.dvd_sub hg f);omega
#print axioms localize
end Budget.Earlier
