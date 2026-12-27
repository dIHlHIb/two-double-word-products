import Bounds
namespace Budget
open Dyadic
set_option maxHeartbeats 700000
variable {N T G R O x a y b : Int} {t : Bool}

def refE (t : Bool) (G T : Int) :=
  if t then 4*(G*G)-15*(G*T)+6*(T*T) else 5*(G*G)-8*(G*T)+T*T
def refP (t : Bool) (R G T : Int) :=
  if t then (R+3*G-3*T)*(R+3*G-2*T) else (R+3*G-T)*(R+5*G-T)
def price (t : Bool) (R G : Int) := if t then 4*R-39*G else 5*R-48*G

structure Size (T G R : Int) : Prop where
  tp : 0 < T
  g : 256*T ≤ G
  r : 256*G ≤ R
  rt : R*T = G*G
  tt : 0 < T*T
  gt : 256*(T*T) ≤ G*T
  gg : 256*(G*T) ≤ G*G
  rg : 256*(G*G) ≤ G*R
  rr : 256*(G*R) ≤ R*R

theorem size (s : Scale N T G R O) (n : 256 ≤ N) : Size T G R := by
  have u := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt s.pt.pos)
  have v := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt s.pg.pos)
  rw [s.tg] at u
  rw [s.gu] at v
  refine ⟨s.pt.pos,u,v,by rw [←s.gu,Int.mul_right_comm,s.tg],
    Int.mul_pos s.pt.pos s.pt.pos,?_,?_,?_,?_⟩
  · rw [←Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt s.pt.pos)
  · rw [←Int.mul_left_comm]; exact Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt s.pg.pos)
  · rw [←Int.mul_left_comm]; exact Int.mul_le_mul_of_nonneg_left v (Int.le_of_lt s.pg.pos)
  · rw [←Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt s.pu.pos)

theorem compareRef (z : Size T G R) (t : Bool) :
    0 < refP t R G T ∧ 0 < refE t G T ∧
    refP t R G T * (price t R G * (G*G)) <
      (R*(R*R))*refE t G T := by
  obtain ⟨tp,g,r,rt,tt,gt,gg,rg,rr⟩ := z
  have id : refP t R G T = R*R +
      (if t then 6*(G*R) + refE t G T else 8*(G*R) + 8*(G*G) + refE t G T) := by
    cases t <;> simp only [refP,refE,Bool.false_eq_true,↓reduceIte,Int.add_mul,
      Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm R 3,
      Int.mul_left_comm G 3,Int.mul_left_comm T 3,Int.mul_left_comm R 2,
      Int.mul_left_comm G 2,Int.mul_left_comm T 2,Int.mul_left_comm R 5,
      Int.mul_left_comm G 5,Int.mul_left_comm T 5,Int.mul_comm T R,Int.mul_comm R G,
      Int.mul_comm T G,rt] <;> omega
  rw [id]
  have gr := Int.mul_pos (by omega : 0 < G) (by omega : 0 < R)
  have u := Int.mul_le_mul_of_nonneg_left rg (show 0 ≤ G by omega)
  rw [Int.mul_left_comm] at u
  have w : R*(G*T) = G*(G*G) := by rw [Int.mul_left_comm,rt]
  have v : R*(T*T) = G*(G*T) := by rw [←Int.mul_assoc,rt,Int.mul_assoc]
  have b : price t R G * (R*R +
      (if t then 6*(G*R) + refE t G T else 8*(G*R) + 8*(G*G) + refE t G T)) <
      R*(R*R) * (if t then 4 else 5) - (if t then 15 else 8)*(G*(R*R)) := by
    have pos := Int.mul_pos (show 0 < G by omega) (show 0 < G*G by omega)
    have aux := Int.mul_le_mul_of_nonneg_left gg (show 0 ≤ G by omega)
    rw [Int.mul_left_comm] at aux
    have aux' := Int.mul_le_mul_of_nonneg_left gt (show 0 ≤ G by omega)
    rw [Int.mul_left_comm] at aux'
    have := Int.mul_pos (by omega : 0 < G) tt
    cases t <;> simp only [refE,price,Bool.false_eq_true,↓reduceIte,Int.add_mul,Int.sub_mul,
      Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm R 4,Int.mul_left_comm R 5,
      Int.mul_left_comm R 6,Int.mul_left_comm R 8,Int.mul_left_comm R 15,
      Int.mul_left_comm G 4,Int.mul_left_comm G 5,Int.mul_left_comm G 6,
      Int.mul_left_comm G 8,Int.mul_left_comm G 15,Int.mul_left_comm R G,
      Int.mul_comm R G,Int.mul_comm (R*R) 4,Int.mul_comm (R*R) 5,
      Int.mul_left_comm R 4, Int.mul_left_comm R 5,w,v,rt] <;> omega
  have bb := Int.mul_lt_mul_of_pos_right b (show 0 < G*G by omega)
  rw [Int.mul_comm (price ..),Int.mul_assoc,Int.sub_mul,Int.mul_assoc (R*(R*R)),
    Int.mul_assoc _ (G*(R*R)),Int.mul_assoc G (R*R),Int.mul_left_comm G (R*R),
    show (R*R)*(G*(G*G)) = (R*(R*R))*(G*T) by rw [Int.mul_comm R (R*R),Int.mul_assoc (R*R) R,w]] at bb
  have pos := Int.mul_pos (show 0 < R*(R*R) from Int.mul_pos (by omega) (by omega)) tt
  cases t <;> simp only [refE,Bool.false_eq_true,↓reduceIte,Int.mul_add,Int.mul_sub,
    Int.mul_left_comm (R*(R*R)) 4,Int.mul_left_comm (R*(R*R)) 5,Int.mul_left_comm (R*(R*R)) 15,
    Int.mul_left_comm (R*(R*R)) 8,Int.mul_left_comm (R*(R*R)) 6] at bb ⊢ <;> omega


def Hit (N T G R : Int) (t : Bool) (x a y b : Int) :=
  refE t G T * ((x+a)*(y+b)) ≤ refP t R G T * err N t x a y b

theorem localize (s : Scale N T G R O) (n : 256 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b) (hit : Hit N T G R t x a y b) :
    x*y ≤ 2*(R*R) ∧ R+2*G ≤ x ∧ R+2*G ≤ y ∧
    x+y < 2*R+13*G ∧ x+a+(y+b) < 2*R+11*G ∧
    (if t then 19*(G*G) else 24*(G*G)) < 5*err N t x a y b := by
  have sz := size s n
  obtain ⟨bp,_,cmp⟩ := compareRef sz t
  obtain ⟨tp,g,r,rt,tt,gt,gg,rg,rr⟩ := sz
  have xl := i.lo; have yl := k.lo; have al := i.low; have bl := k.low
  have := bounds a; have := bounds b
  have dom := Int.mul_le_mul (show R-G ≤ x+a by omega) (show R-G ≤ y+b by omega)
    (by omega) (by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm R G] at dom
  have pos : 0 < (x+a)*(y+b) := by omega
  have r3 := Int.mul_pos s.pu.pos (show 0 < R*R by omega)
  have cut : price t R G * (G*G) * ((x+a)*(y+b)) < (R*(R*R))*err N t x a y b := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt bp)
    have u := Int.mul_lt_mul_of_pos_right cmp pos
    have v := Int.mul_le_mul_of_nonneg_left hit (Int.le_of_lt r3)
    rw [Int.mul_assoc (refP ..),Int.mul_assoc (R*(R*R))] at u
    rw [Int.mul_left_comm _ (refP ..)] at v
    omega
  have priceLo : (if t then 19 else 24)*R < 5*price t R G := by
    cases t <;> simp [price] <;> omega
  let c : Int := if t then 19 else 24
  have cheap : c*(G*G)*((x+a)*(y+b)) < R*R*(5*err N t x a y b) := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.pu.pos)
    have w := Int.mul_lt_mul_of_pos_right
      (Int.mul_lt_mul_of_pos_right priceLo (show 0 < G*G by omega)) pos
    rw [Int.mul_comm _ R,Int.mul_assoc R,Int.mul_assoc R,Int.mul_assoc 5,Int.mul_assoc 5] at w
    rw [Int.mul_left_comm (R*R) 5,Int.mul_left_comm R 5,←Int.mul_assoc R (R*R)]
    unfold c; omega
  have cc := costs s i k t
  have mn := Int.mul_pos (show 0 < R*R by omega) (show 0 < G*G by omega)
  have coarse (d : Int) (_dp : 0 ≤ d) (h : d*(R*R) ≤ 100*((x+a)*(y+b))) :
      c*d*(G*G) < 500*err N t x a y b := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ R*R by omega)
    have cp : 0 ≤ c := by unfold c; split <;> decide
    have f := Int.mul_le_mul_of_nonneg_left h
      (Int.mul_nonneg cp (show 0 ≤ G*G by omega))
    rw [Int.mul_left_comm _ 100,show c*(G*G)*(d*(R*R)) = R*R*(c*d*(G*G)) by ac_rfl] at f
    rw [Int.mul_left_comm (R*R) 5] at cheap
    rw [Int.mul_left_comm (R*R) 500]; omega
  have hi : x*y ≤ 2*(R*R) := by
    apply Int.le_of_not_gt; intro h
    have := floorProduct s i k h
    rw [Int.sub_mul R G,Int.mul_sub R,Int.mul_sub G,Int.mul_comm R G] at this
    have v := coarse 198 (by decide) (by omega)
    have e := cc.1
    rw [Int.mul_comm T G] at e
    cases t <;> simp only [c,Bool.false_eq_true,↓reduceIte,Int.mul_assoc] at v e <;> omega
  have unit : ¬(x=R ∨ y=R) := by
    intro h
    have e := cc.2.1 h
    have v := coarse 99 (by decide) (by omega)
    rw [Int.mul_comm T G] at e
    cases t <;> simp only [c,Bool.false_eq_true,↓reduceIte,Int.mul_assoc] at v e <;> omega
  have := i.gap; have := k.gap
  have p := Int.mul_nonneg (show 0 ≤ x+a-R by omega) (show 0 ≤ y+b-R by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (x+a) R] at p
  have q : R*R ≤ (x+a)*(y+b) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have v := coarse 100 (by decide) (by omega)
  have sum : x+a+(y+b) < 2*R+11*G := by
    apply Int.lt_of_not_ge; intro h
    have hh := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt s.pu.pos)
    rw [Int.mul_add,Int.mul_add,Int.mul_left_comm R 2,Int.mul_left_comm R 11,Int.mul_comm R G] at hh
    have pr : 0 < price t R G := by unfold price; split <;> omega
    have lower := Int.mul_le_mul_of_nonneg_left
      (show R*R+11*(G*R) ≤ (x+a)*(y+b) by omega) (Int.le_of_lt (Int.mul_pos pr (show 0 < G*G by omega)))
    have bad : price t R G * (R+11*G) * (G*G) < R*R*err N t x a y b := by
      apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.pu.pos)
      rw [←Int.mul_assoc R (R*R),show R*(price t R G*(R+11*G)*(G*G)) =
        price t R G*(G*G)*(R*R+11*(G*R)) by
          rw [show R*R+11*(G*R)=(R+11*G)*R by rw [Int.add_mul,Int.mul_assoc 11]]; ac_rfl]
      omega
    have e := cc.2.2 hi
    rw [Int.mul_comm T G] at e
    have m : R*R*(G*T) = G*R*(G*G) := by
      rw [Int.mul_assoc,Int.mul_left_comm R G,rt]; ac_rfl
    have aux := Int.mul_le_mul_of_nonneg_right rg (show 0 ≤ G*G by omega)
    rw [Int.mul_assoc 256] at aux
    cases t <;> simp only [price,Bool.false_eq_true,↓reduceIte] at e bad
    · have u := Int.mul_le_mul_of_nonneg_left e (show 0 ≤ R*R by omega)
      simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm R 11,
        Int.mul_left_comm G 11,Int.mul_comm R G,Int.mul_left_comm R G,
        Int.mul_left_comm R 5] at u bad aux
      have := Int.mul_pos (show 0 < G*G by omega) (show 0 < G*G by omega)
      rw [Int.mul_assoc] at this; omega
    · have u := Int.mul_le_mul_of_nonneg_left e (show 0 ≤ R*R by omega)
      rw [Int.mul_left_comm _ 2,Int.mul_add,m,Int.mul_left_comm _ 8] at u
      simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm R 11,
        Int.mul_left_comm G 11,Int.mul_comm R G,Int.mul_left_comm R G] at u bad aux
      have := Int.mul_pos (show 0 < G*G by omega) (show 0 < G*G by omega)
      rw [Int.mul_assoc] at this; omega
  refine ⟨hi,by omega,by omega,by omega,sum,?_⟩
  cases t <;> simp only [c,Bool.false_eq_true,↓reduceIte,Int.mul_assoc] at v ⊢ <;> omega
#print axioms compareRef
#print axioms localize
end Budget
