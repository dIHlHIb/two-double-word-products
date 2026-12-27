import Costs
import Witness
import Third
namespace Budget
open Dyadic
set_option maxHeartbeats 600000
variable {N T G R O x a y b : Int}

theorem upper (s : Scale N T G R O) (n : 256 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b) (t : Bool) :
    let E := err N t x a y b
    let P := (x+a)*(y+b)
    let L := (N+1)*((N+1)*E)
    if t then 2*(N*L) ≤ (8*N+1)*P else L ≤ 5*P := by
  dsimp only
  have z := s.sizes
  have g := Int.le_of_lt s.pg.pos
  have nn := Int.le_of_lt s.n.pos
  have h := Int.mul_le_mul_of_nonneg_right n g
  rw [s.gu] at h
  have f := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt s.pu.pos)
  rw [Int.mul_left_comm] at f
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have rg := Int.mul_pos s.pu.pos s.pg.pos
  have m := Int.mul_le_mul_of_nonneg_left h g
  rw [Int.mul_left_comm,Int.mul_comm G R] at m
  have l := costs s i k t
  have fa := i.low; have fb := k.low; have := bounds a; have := bounds b
  have xl := i.lo; have yl := k.lo
  have d := Int.mul_le_mul (show R-G ≤ x+a by omega) (show R-G ≤ y+b by omega)
    (by omega) (by omega)
  have u : 256*(T*G) ≤ G*G := by
    have t' := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt s.pt.pos)
    rw [s.tg] at t'
    have t'' := Int.mul_le_mul_of_nonneg_right t' g
    rw [Int.mul_assoc] at t''; exact t''
  have np : 0 ≤ N+1 := by omega
  have eg : (N+1)*((N+1)*(G*G))=(R+G)*(R+G) := by
    rw [Int.mul_left_comm (N+1) G,←Int.mul_assoc,Int.add_mul,Int.one_mul,s.gu]
  have mul {c d : Int} (v : c*err N t x a y b ≤ d*(G*G)) :
      c*((N+1)*((N+1)*err N t x a y b)) ≤ d*((R+G)*(R+G)) := by
    have r := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left v np) np
    rw [Int.mul_left_comm (N+1) c,Int.mul_left_comm (N+1) c,
       Int.mul_left_comm (N+1) d,Int.mul_left_comm (N+1) d,eg] at r
    exact r
  have strong {E : Int} (hh : E ≤ 4*((x+a)*(y+b))) :
      2*(N*E) ≤ (8*N+1)*((x+a)*(y+b)) := by
    have j := Int.mul_le_mul_of_nonneg_left hh nn
    rw [Int.mul_left_comm] at j
    rw [Int.add_mul,Int.one_mul,Int.mul_assoc]
    have := Int.mul_nonneg (show 0 ≤ x+a by omega) (show 0 ≤ y+b by omega)
    omega
  have dp := Int.mul_pos (show 0 < R-G by omega) (show 0 < R-G by omega)
  have lo : 9*((R+G)*(R+G)) ≤ 10*((R-G)*(R-G)) := by
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm G R]
    omega
  by_cases hi : x*y ≤ 2*(R*R)
  · by_cases unit : x=R ∨ y=R
    · have r := l.2.1 unit
      split
      next ht =>
        rw [if_pos ht] at r
        have := mul (c:=10) (d:=36) (by omega)
        apply strong; omega
      next ht =>
        rw [if_neg ht] at r
        have := mul (c:=1) (d:=4) (by omega)
        omega
    have := i.gap; have := k.gap
    have dom := Int.mul_le_mul (show R+G ≤ x+a by omega) (show R+G ≤ y+b by omega)
      (by omega) (by omega)
    have r := l.2.2 hi
    split
    next ht =>
      rw [if_pos ht] at r
      have a' := Int.mul_le_mul_of_nonneg_left r nn
      rw [Int.mul_left_comm N 2,Int.mul_add,Int.mul_left_comm N 8,←Int.mul_assoc N T,s.tg] at a'
      have e' := mul (c:=2*N) (d:=8*N+1) (by
        rw [Int.mul_assoc,Int.add_mul,Int.one_mul,Int.mul_assoc]; exact a')
      rw [Int.mul_assoc 2] at e'
      exact Int.le_trans e' (Int.mul_le_mul_of_nonneg_left dom (by omega))
    next ht =>
      rw [if_neg ht] at r
      have := mul (c:=1) (d:=5) (by omega)
      omega
  have lo' := floorProduct s i k (Int.lt_of_not_ge hi)
  have r := l.1
  split
  next ht =>
    rw [if_pos ht] at r
    have := mul (c:=10) (d:=72) (by omega)
    apply strong; omega
  next ht =>
    rw [if_neg ht] at r
    have := mul (c:=1) (d:=9) (by omega)
    omega

end Budget

namespace Products
theorem upperBounds (p k : Nat) (hp : 8 ≤ p) (t : Bool) :
    let n := N p
    let R := n*(n*N k)
    ∀ x a y b, valid p x a → valid p y b → R ≤ x → x < 2*R →
    R ≤ y → y < 2*R →
    let E := Dyadic.mag (loss p t x a y b)
    let P := (x+a)*(y+b)
    let L := (n+1)*((n+1)*E)
    if t then 2*(n*L) ≤ (8*n+1)*P else L ≤ 5*P := by
  dsimp only
  intro x a y b u v xl xu yl yu
  have h : 3 ≤ p := by omega
  have s := Dyadic.scales p k h
  have i := Budget.input s xl xu (Budget.sameValid h u)
  have j := Budget.input s yl yu (Budget.sameValid h v)
  unfold loss
  rw [Budget.sameRun h]
  exact Budget.upper s (Dyadic.radix_ge (k:=8) hp) i j t

example : 257*(257*Dyadic.mag (loss 8 false 66048 255 66560 255)) ≤
    5*((66048+255)*(66560+255)) :=
  upperBounds 8 0 (by decide) false _ _ _ _ (first (p:=8) (by decide)).1
    (first (p:=8) (by decide)).2.1 (by decide) (by decide) (by decide) (by decide)
example : 2*(256*(257*(257*Dyadic.mag (loss 8 true 66048 253 66048 254)))) ≤
    (8*256+1)*((66048+253)*(66048+254)) :=
  upperBounds 8 0 (by decide) true _ _ _ _ (third (p:=8) (by decide)).1
    (third (p:=8) (by decide)).2.1 (by decide) (by decide) (by decide) (by decide)
#print axioms upperBounds
end Products
