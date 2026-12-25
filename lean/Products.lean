import Binary
open Binary
namespace Products

def fast (p : Nat) (h w : Int) : Int × Int :=
  let z := rn p (h+w)
  let d := rn p (z-h)
  (z, rn p (w-d))

def product (p : Nat) (third : Bool) (x a y b : Int) : Int × Int :=
  let h := rn p (x*y)
  let e := x*y-h
  let j := if third then
    let r := rn p (a*b)
    let q := rn p (x*b+r)
    rn p (a*y+q)
  else
    let q := rn p (x*b)
    let v := rn p (a*y)
    rn p (q+v)
  fast p h (rn p (e+j))

def valid (p : Nat) (x a : Int) := Word p x ∧ Word p a ∧ strong p x a
def loss (p : Nat) (third : Bool) (x a y b : Int) :=
  let result := product p third x a y b
  (x+a)*(y+b) - (result.1+result.2)

def N (p : Nat) : Int := ↑(2^p : Nat)

theorem nadd (p k : Nat) : N (p+k) = N p*N k := by
  unfold N; rw [Nat.pow_add, Int.ofNat_mul]

theorem block {p k : Nat} {x y : Int} (q : Int)
    (lo : N p*N k ≤ x) (hi : x < 2*N p*N k)
    (dy : y = 2*q*N k) (b : -N k < x-y ∧ x-y < N k) :
    rn p x = y := by
  have hk : 0 < N k := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hp : 0 < N p := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have hx := Int.mul_pos hp hk
  rw [Int.mul_assoc] at hi
  rw [← nadd] at hx lo hi
  unfold N at hx lo hi
  have hs := shift_binade (p:=p) (k:=k) (x:=x) (by omega) (by rw [Nat.pow_succ]; omega)
  unfold rn rnWith
  rw [hs]
  have h := grid_err even (Nat.pow_pos (n:=k+1) (by decide : 0 < 2)) x
  have hh := grid_dvd even (2^(k+1)) x
  have dd : (↑(2^(k+1):Nat):Int) = 2*N k := by unfold N; rw [Nat.pow_succ]; omega
  have dv : (↑(2^(k+1):Nat):Int) ∣ y := ⟨q, by rw [dd,dy,Int.mul_right_comm]⟩
  obtain ⟨z,hz⟩ := Int.dvd_sub hh dv
  have a : 0 < (↑(2^(k+1):Nat):Int) := by omega
  rcases Int.lt_trichotomy z 0 with e|e|e
  · have := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.le_of_lt a)
    rw [Int.mul_neg_one] at this; omega
  · rw [e, Int.mul_zero] at hz; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt a)
    rw [Int.mul_one] at this; omega

theorem powN (p : Nat) : (2:Int)^p = N p := by
  unfold N; induction p with
  | zero => rfl
  | succ p ih => rw [Int.pow_succ, Nat.pow_succ, Int.ofNat_mul, ih]; rfl

theorem midpoint {p : Nat} (hp : 8 ≤ p) :
    let n := N p
    rn p (2*n*n*n+2*n*n) = 2*n*n*n := by
  have ha : 256 ≤ N p := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have dv : 4 ∣ N p := Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show 2 ≤ p by omega))
  have e : rn p (N p+1) = N p := by
    have hs := shift_binade (p:=p) (k:=0) (x:=N p+1) (by rw [Nat.add_zero]; unfold N at *; omega)
      (by rw [Nat.pow_succ]; unfold N at *; omega)
    unfold rn rnWith
    rw [hs]
    change (if 2*((N p+1)%2) > 2 ∨ (2*((N p+1)%2) = 2 ∧ ((N p+1)/2%2 == 1) = true)
        then (2:Int)*((N p+1)/2+1) else 2*((N p+1)/2)) = N p
    obtain ⟨q,hq⟩ := dv
    rw [if_neg (by simp only [beq_iff_eq]; omega)]; omega
  have s := rn_scale (p:=p) (by omega) (N p+1) (p+p+1)
  rw [e, Int.pow_succ, show (2:Int)^(p+p) = N (p+p) by exact powN _, nadd] at s
  dsimp only
  have l : (N p+1)*(N p*N p*2) = 2*N p*N p*N p+2*N p*N p := by
    rw [Int.add_mul, Int.one_mul]; simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
  rw [l] at s
  rw [s]; simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]

theorem block2 {p k : Nat} (hp : 8 ≤ p) {x y : Int} (q : Int)
    (lo : N p*N k ≤ 2*x) (hi : 2*x < 2*N p*N k)
    (dy : 2*y = 2*q*N k) (b : -N k < 2*x-2*y ∧ 2*x-2*y < N k) :
    rn p x = y := by
  have h := block q lo hi dy b
  rw [Int.mul_comm 2 x, rn_twice (by omega)] at h; omega

#print axioms block
#print axioms midpoint

end Products
