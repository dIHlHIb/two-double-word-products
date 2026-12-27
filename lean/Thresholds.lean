import Bounds
namespace Budget.Earlier
open Dyadic
set_option maxHeartbeats 700000
set_option linter.unusedVariables false
variable {N T G R O x a y b h e q v m j w : Int} {t : Bool}

def lossAt (t : Bool) (G T : Int) :=
  if t then 4*(G*G)-15*(G*T)+6*(T*T) else 5*(G*G)-8*(G*T)+T*T
def prodAt (t : Bool) (R G T : Int) :=
  if t then (R+3*G-3*T)*(R+3*G-2*T) else (R+3*G-T)*(R+5*G-T)
def line (t : Bool) (G T : Int) :=
  if t then 4*(G*G)-39*(G*T) else 5*(G*G)-48*(G*T)
structure Large (T G R : Int) : Prop where
  tp : 0 < T
  tg : 256*T ≤ G
  gr : 256*G ≤ R
  rt : R*T=G*G
  tt : 0 < T*T
  gt : 0 < G*T
  gg : 0 < G*G
  sg : 256*(T*T) ≤ G*T
  sd : 256*(G*T) ≤ G*G
  sv : 256*(G*G) ≤ G*R
  su : 256*(G*R) ≤ R*R
  uv : G*T*(R*R) = G*G*(G*R)

theorem large (s : Scale N T G R O) (n : 256 ≤ N) : Large T G R := by
  have tp := s.pt.pos;have gp := s.pg.pos;have rp := s.pu.pos
  have l := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt tp)
  have r := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt gp)
  rw [s.tg] at l;rw [s.gu] at r
  have e : R*T=G*G := by rw [←s.gu,Int.mul_right_comm,s.tg]
  refine ⟨tp,l,r,e,Int.mul_pos tp tp,Int.mul_pos gp tp,Int.mul_pos gp gp,?_,?_,?_,?_,?_⟩
  · rw [← Int.mul_assoc];exact Int.mul_le_mul_of_nonneg_right l (by omega)
  · rw [Int.mul_left_comm];exact Int.mul_le_mul_of_nonneg_left l (by omega)
  · rw [Int.mul_left_comm];exact Int.mul_le_mul_of_nonneg_left r (by omega)
  · rw [← Int.mul_assoc];exact Int.mul_le_mul_of_nonneg_right r (by omega)
  · rw [← Int.mul_assoc,Int.mul_assoc G,Int.mul_comm T R,e,Int.mul_comm G (G*G),Int.mul_assoc]

theorem prices (z : Large T G R) (t : Bool) :
    0 < prodAt t R G T ∧ 0 < lossAt t G T ∧ 0 < line t G T ∧
    prodAt t R G T * line t G T < lossAt t G T * (R*R) := by
  have ⟨_,_,_,rt,_,_,_,_,_,_,_,uv⟩ := z
  have p1 : prodAt false R G T = R*R+8*(G*R)+13*(G*G)-8*(G*T)+T*T := by
    simp only [prodAt,Bool.false_eq_true,↓reduceIte,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,
      Int.mul_assoc,Int.mul_left_comm R 5,Int.mul_left_comm G 5,Int.mul_left_comm T 5,
      Int.mul_comm T G,Int.mul_comm T R,Int.mul_comm R G,rt];omega
  have p3 : prodAt true R G T = R*R+6*(G*R)+4*(G*G)-15*(G*T)+6*(T*T) := by
    simp only [prodAt,↓reduceIte,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,
      Int.mul_assoc,Int.mul_left_comm R 3,Int.mul_left_comm G 3,Int.mul_left_comm T 3,
      Int.mul_left_comm R 2,Int.mul_left_comm G 2,Int.mul_left_comm T 2,
      Int.mul_comm T G,Int.mul_comm T R,Int.mul_comm R G,rt];omega
  have uu : G*T*(G*R)=G*G*(G*G) := by
    rw [Int.mul_comm G R, ←Int.mul_assoc,Int.mul_assoc G,Int.mul_comm T R,rt,
      Int.mul_comm G (G*G),Int.mul_assoc]
  have pp := Int.mul_pos z.gg z.gg
  have du := Int.mul_pos z.gt z.gg
  have tt := Int.mul_pos z.tt (Int.mul_pos (show 0 < R by omega) (show 0 < R by omega))
  have dd := Int.mul_pos z.gg (show 0 < G*R by omega)
  cases t
  · have g : 0 < line false G T := by simp only [line,Bool.false_eq_true,↓reduceIte];omega
    refine ⟨by omega,by simp only [lossAt,Bool.false_eq_true,↓reduceIte];omega,g,?_⟩
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right
      (show prodAt false R G T ≤ R*R+8*(G*R)+13*(G*G) by omega) (Int.le_of_lt g))
    rw [Int.mul_comm]
    simp only [line,lossAt,Bool.false_eq_true,↓reduceIte,Int.add_mul,Int.sub_mul,Int.mul_add,
      Int.mul_assoc 5,Int.mul_assoc 48,Int.mul_assoc 8,Int.mul_left_comm (G*G) 8,
      Int.mul_left_comm (G*T) 8,Int.mul_left_comm (G*G) 13,Int.mul_left_comm (G*T) 13,uu,uv]
    omega
  · have g : 0 < line true G T := by simp only [line,↓reduceIte];omega
    refine ⟨by omega,by simp only [lossAt,↓reduceIte];omega,g,?_⟩
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right
      (show prodAt true R G T ≤ R*R+6*(G*R)+4*(G*G) by omega) (Int.le_of_lt g))
    rw [Int.mul_comm]
    simp only [line,lossAt,↓reduceIte,Int.add_mul,Int.sub_mul,Int.mul_add,
      Int.mul_assoc 4,Int.mul_assoc 39,Int.mul_assoc 6,Int.mul_assoc 15,Int.mul_left_comm (G*G) 6,
      Int.mul_left_comm (G*T) 6,Int.mul_left_comm (G*G) 4,Int.mul_left_comm (G*T) 4,uu,uv]
    omega
#print axioms prices
end Budget.Earlier
