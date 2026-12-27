import Directions
namespace Products
open Budget Dyadic
set_option maxHeartbeats 800000
def Optimal (t : Bool) (T G R x a y b : Int) :=
  if t then x=R+2*G ∧ y=R+2*G ∧ a=G-3*T ∧ b=G-2*T
  else a=G-T ∧ b=G-T ∧ ((x=R+2*G ∧ y=R+4*G) ∨ (x=R+4*G ∧ y=R+2*G))

theorem maximum (p k : Nat) (hp : 8 ≤ p) (t : Bool) :
    let T := N k
    let G := N p*T
    let R := N p*G
    ∀ x a y b, valid p x a → valid p y b → R ≤ x → x < 2*R → R ≤ y → y < 2*R →
    let lhs := refP t R G T * mag (loss p t x a y b)
    let rhs := refE t G T * ((x+a)*(y+b))
    lhs ≤ rhs ∧ (lhs=rhs → Optimal t T G R x a y b) := by
  dsimp only
  intro x a y b vx vy xl xu yl yu
  have h : 3 ≤ p := by omega
  have s := scales p k h
  have i := input s xl xu (sameValid h vx)
  have l := input s yl yu (sameValid h vy)
  have n : 256 ≤ radix p := radix_ge (k:=8) hp
  unfold loss
  rw [sameRun h]
  change refP t (radix p*(radix p*radix k)) (radix p*radix k) (radix k) *
      err (radix p) t x a y b ≤ refE t (radix p*radix k) (radix k)*((x+a)*(y+b)) ∧
    (refP t (radix p*(radix p*radix k)) (radix p*radix k) (radix k) * err (radix p) t x a y b =
      refE t (radix p*radix k) (radix k)*((x+a)*(y+b)) → Optimal t (radix k) (radix p*radix k) (radix p*(radix p*radix k)) x a y b)
  generalize radix k = T at *
  generalize radix p*T = G at *
  generalize radix p*G = R at *
  suffices refP t R G T * err (radix p) t x a y b ≤ refE t G T * ((x+a)*(y+b)) ∧
      (refP t R G T * err (radix p) t x a y b = refE t G T * ((x+a)*(y+b)) →
        Optimal t T G R x a y b) by exact this
  by_cases hit : Hit (radix p) T G R t x a y b
  · have f : Optimal t T G R x a y b ∧ err (radix p) t x a y b ≤ refE t G T ∧
        (x+a)*(y+b) = refP t R G T := by
      cases t
      · obtain ⟨ae,be,pair,u⟩ := firstOnly s n i l hit
        refine ⟨⟨ae,be,pair⟩,u,?_⟩
        change _ = (R+3*G-T)*(R+5*G-T)
        rcases pair with pair|pair
        · congr 1 <;> omega
        rw [Int.mul_comm]; congr 1 <;> omega
      obtain ⟨hx,hy,ha,hb,u⟩ := thirdOnly s n i l hit
      refine ⟨⟨hx,hy,ha,hb⟩,u,?_⟩
      change _ = (R+3*G-3*T)*(R+3*G-2*T)
      congr 1 <;> omega
    refine ⟨?_,fun _ => f.1⟩
    rw [f.2.2,Int.mul_comm (refE ..)]
    exact Int.mul_le_mul_of_nonneg_left f.2.1 (Int.le_of_lt (compareRef (size s n) t).1)
  unfold Hit at hit
  omega

theorem swapFirst (p : Nat) (x a y b : Int) :
    loss p false y b x a = loss p false x a y b := by
  simp only [loss,product,Bool.false_eq_true,↓reduceIte,Int.mul_comm y x,Int.mul_comm y a,
    Int.mul_comm b x,Int.mul_comm (y+b) (x+a),Int.add_comm (Binary.rn p (a*y)) (Binary.rn p (x*b))]

theorem scaleLoss {p : Nat} (hp : 0 < p) (k : Nat) (x a y b : Int) (t : Bool) :
    loss p t (x*N k) (a*N k) (y*N k) (b*N k) = loss p t x a y b*(N k*N k) := by
  have mul (u v : Int) : u*N k*(v*N k) = u*v*(N k*N k) := by ac_rfl
  have rn (u : Int) : Binary.rn p (u*(N k*N k)) = Binary.rn p u*(N k*N k) := by
    rw [←nadd,←powN,Binary.rn_scale hp]
  cases t <;> simp only [loss,product,fast,Bool.false_eq_true,↓reduceIte,←Int.add_mul,
    ←Int.sub_mul,mul,rn]

theorem attained (p k : Nat) (hp : 8 ≤ p) (t : Bool) :
    let T := N k
    let G := N p*T
    let R := N p*G
    ∀ x a y b, Optimal t T G R x a y b →
      valid p x a ∧ valid p y b ∧ R ≤ x ∧ x < 2*R ∧ R ≤ y ∧ y < 2*R ∧
      (x+a)*(y+b) = refP t R G T ∧ loss p t x a y b = refE t G T := by
  intro T G R x a y b opt
  have hp' : 0 < p := by omega
  have s := scales p k (by omega)
  have z := size s (radix_ge (k:=8) hp)
  have g : 0 < G := s.pg.pos
  have r : 256*G ≤ R := z.r
  have val {u v : Int} (h : valid p u v) : valid p (u*T) (v*T) := by
    unfold valid Binary.Word Binary.strong at *
    rw [←Int.add_mul,show T=(2:Int)^k from (powN k).symm,Binary.rn_scale hp',Binary.rn_scale hp',
      Binary.rn_scale hp',h.1,h.2.1,h.2.2]
    exact ⟨rfl,rfl,rfl⟩
  have top (i : Int) : (N p*N p+i*N p)*T = R+i*G := by
    unfold R G; rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc]
  have bot (i : Int) : (N p-i)*T = G-i*T := by rw [Int.sub_mul]
  have l1 := first hp
  have l3 := third hp
  dsimp only at l1 l3
  have w1 := val l1.1; have w2 := val l1.2.1
  have w3 := val l3.1; have w4 := val l3.2.1
  simp only [top,bot,Int.one_mul] at w1 w2 w3 w4
  have f : loss p false (R+2*G) (G-T) (R+4*G) (G-T) = refE false G T := by
    have u := scaleLoss hp' k (N p*N p+2*N p) (N p-1) (N p*N p+4*N p) (N p-1) false
    rw [l1.2.2,top,top,bot,Int.one_mul] at u
    rw [u]
    simp only [refE,Bool.false_eq_true,↓reduceIte,Int.add_mul,Int.sub_mul,Int.one_mul,
      show G=N p*T by rfl,show T=N k by rfl,Int.mul_assoc,Int.mul_left_comm (N k) (N p)]
  cases t
  · change _ ∧ _ ∧ (_ ∨ _) at opt
    obtain ⟨rfl,rfl,h⟩ := opt
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨w1,w2,by omega,by omega,by omega,by omega,?_,f⟩
      change _ = (R+3*G-T)*(R+5*G-T)
      congr 1 <;> omega
    refine ⟨w2,w1,by omega,by omega,by omega,by omega,?_,(swapFirst ..).trans f⟩
    change _ = (R+3*G-T)*(R+5*G-T)
    rw [Int.mul_comm]; congr 1 <;> omega
  · change x=_ ∧ y=_ ∧ a=_ ∧ b=_ at opt
    obtain ⟨rfl,rfl,rfl,rfl⟩ := opt
    refine ⟨w3,w4,by omega,by omega,by omega,by omega,?_,?_⟩
    · change _ = (R+3*G-3*T)*(R+3*G-2*T)
      congr 1 <;> omega
    have u := scaleLoss hp' k (N p*N p+2*N p) (N p-3) (N p*N p+2*N p) (N p-2) true
    rw [l3.2.2,top,bot,bot] at u
    rw [u]
    simp only [refE,↓reduceIte,Int.add_mul,Int.sub_mul,show G=N p*T by rfl,
      show T=N k by rfl,Int.mul_assoc,Int.mul_left_comm (N k) (N p)]
#print axioms maximum
#print axioms attained
end Products

namespace Products
open Budget Dyadic
theorem eight (t : Bool) :
    let x := 66048
    let a := if t then 253 else 255
    let y := if t then 66048 else 66560
    let b := if t then 254 else 255
    refP t 65536 256 1 * mag (loss 8 t x a y b) = refE t 256 1 * ((x+a)*(y+b)) := by
  intro x a y b
  have o : Optimal t 1 256 65536 x a y b := by unfold x a y b; cases t <;> simp [Optimal]
  obtain ⟨u,v,xl,xu,yl,yu,den,num⟩ := attained 8 0 (by decide) t x a y b o
  apply Int.le_antisymm (maximum 8 0 (by decide) t x a y b u v xl xu yl yu).1
  rw [num,den]
  cases t <;> decide
example : loss 8 false 66560 255 66048 255 = 325633 :=
  (attained 8 0 (by decide) false _ _ _ _ (by simp [Optimal,N])).2.2.2.2.2.2.2
#print axioms eight
end Products
