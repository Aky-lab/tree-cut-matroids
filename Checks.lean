import Std
set_option autoImplicit false
namespace TreeCuts

/-- Count replacement in a tight block. v,w,i count vertices of the
two blocks and their intersection. -/
theorem replace_tight (v w i outside inside : Nat)
    (hu : v + outside + i ≤ v + w)
    (hi : inside + 1 ≤ i) : outside + inside + 1 ≤ w := by omega

/-- For merging, a shared selected pair supplies a nonempty intersection.
The shared selected count c is bounded by the intersection test. -/
theorem merge_tight (v w i c u : Nat)
    (hi : c + 1 ≤ i) (cap : u + i + 1 ≤ v + w)
    (cover : v + w ≤ u + c + 2) :
    u + i + 1 = v + w ∧ c + 1 = i := by omega

/-- A lifted proper test containing the joined vertices is slack.
The other exceptional case deletes one arbitrary member of the full block. -/
theorem contract_capacity (oldVertices oldCount retired : Nat)
    (test : oldCount + 1 ≤ oldVertices)
    (slack : oldCount + 1 < oldVertices ∨ retired = 1)
    (present : retired ≤ oldCount) :
    oldCount - retired + 1 ≤ oldVertices - 1 := by omega

/-- Right endpoint of the individual homogeneous degree estimate. -/
theorem side_degree (m side internal across outside : Nat)
    (h : internal + across + outside = m)
    (hside : side ≤ m) (test : internal + 1 ≤ side) :
    2*internal + across + 1 ≤ 2*m := by omega

/-- Numerical loss from a centroid split, before rounding. -/
theorem centroid (a b : Int) (ha : b ≤ 2*a) (hb : a ≤ 2*b) :
    2*(a+b)^2 ≤ 9*a*b := by
  have hn := Int.mul_nonneg (show 0 ≤ 2*a-b by omega) (show 0 ≤ 2*b-a by omega)
  grind

/-- The nontrivial small rectangle in the distance-three contraction.
Two starts in the left interval are necessarily consecutive. -/
theorem two_by_two (n i j : Nat) (disjoint : i+1 < j)
    (right : j+1 < n) (first : j ≤ i+3 ∧ i+3 ≤ j+1)
    (second : j ≤ i+4 ∧ i+4 ≤ j+1) :
    j = i+3 ∧ 1 ≤ i+1 ∧ i+1 ≤ n-4 ∧ j-(i+1)=2 ∧ j+1-i=4 := by omega

/-- Adjacent interchange of two perfect matchings on a cycle of length
four. Equal gain products force a kernel vector, given nonzero gains.
The identity is stated over a scalar interface so it works in any field. -/
theorem four_cycle {K : Type} [Mul K] [Zero K]
    (comm : ∀ a b : K, a*b = b*a)
    (a b c d : K) (hb : b ≠ 0) (eq : a*d = b*c) :
    ∃ x y z w : K, z ≠ 0 ∧ x=a*z ∧ x=b*w ∧ y=c*z ∧ y=d*w := by
  exact ⟨a*b,c*b,b,a,hb,rfl,comm a b,rfl,by rw [comm c b, comm d a, eq]⟩

#print axioms replace_tight
#print axioms merge_tight
#print axioms contract_capacity
#print axioms side_degree
#print axioms centroid
#print axioms two_by_two
#print axioms four_cycle
end TreeCuts
