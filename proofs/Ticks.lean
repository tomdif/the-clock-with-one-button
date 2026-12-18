import Return

/-! Only the additive part of a numerical interpretation is used. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

/-- Every shift admits all signed repetitions as shifts. This says nothing
about composing two different shifts. -/
def Repeatable (X : Type*) [MetricSpace X] : Prop :=
  ∀ u : Shift X, ∃ q : ℤ → Shift X, q 1 = u ∧ (∀ x, (q 0).val x = x) ∧
    ∀ i j, Follows (q i) (q j) (q (i+j))

def AdditiveReading (X : Type*) [MetricSpace X] : Prop :=
  ∃ n : Rule X ≃ ℤ, ∀ F G H, Plus F G H ↔ n H = n F + n G

def FaithfulMove (X : Type*) [MetricSpace X] : Prop :=
  ∀ u : Shift X, Function.Injective u.val

theorem additive_repetition (a : AdditiveReading X) : Repeatable X := by
  obtain ⟨n,hn⟩ := a
  intro u
  let q := fun i : ℤ => (n.symm (i * n (identityRule X))).val u
  have one : q 1 = u := by
    unfold q
    rw [one_mul,n.symm_apply_apply]
    rfl
  have law (i j : ℤ) : Follows (q i) (q j) (q (i+j)) := by
    apply (hn _ _ _).mpr _ u
    rw [n.apply_symm_apply,n.apply_symm_apply,n.apply_symm_apply,add_mul]
  have zero (x : X) : (q 0).val x = x := by
    have e := law 0 0 x
    rw [add_zero] at e
    exact shift_fix (q 0) e.symm x
  exact ⟨q,one,zero,law⟩

theorem repeatable_injective (a : Repeatable X) : FaithfulMove X := by
  intro u
  obtain ⟨q,rfl,z,law⟩ := a u
  have rev : Function.LeftInverse (q (-1)).val (q 1).val := by
    intro x
    rw [← law,neg_add_cancel,z]
  exact rev.injective

/-- A single move with a dense orbit, without supposing even its second
iterate is itself a shift. -/
def Explorer (X : Type*) [MetricSpace X] : Prop :=
  ∃ (u : Shift X) (p : ℤ → X), DenseRange p ∧ ∀ i, u.val (p i) = p (i+1)

/-- The distances along a dense record are unchanged by a time translation. -/
def Record (X : Type*) [MetricSpace X] : Prop :=
  ∃ p : ℤ → X, DenseRange p ∧
    ∀ i j k : ℤ, dist (p (i+k)) (p (j+k)) = dist (p i) (p j)

theorem record_of_repetition (r : Repeatable X) (e : Explorer X) : Record X := by
  obtain ⟨u,p,hp,step⟩ := e
  obtain ⟨q,one,z,law⟩ := r u
  have tick (m i : ℤ) : (q m).val (p i) = p (i+m) := by
    induction m using Int.induction_on with
    | zero => rw [z,add_zero]
    | succ n ih =>
      rw [add_comm _ (1:ℤ),law,one,ih,step]
      congr 1
      omega
    | pred n ih =>
      apply repeatable_injective r (q 1)
      rw [← law,show (1:ℤ) + (-(n:ℤ) - 1) = -(n:ℤ) by omega,ih,one,step]
      congr 1
      omega
  refine ⟨p,hp,?_⟩
  intro i j k
  have d := (q (i-j)).property.2 (p (j+k)) (p j)
  rwa [tick,tick,show j+k+(i-j)=i+k by omega,show j+(i-j)=i by omega] at d

#print axioms additive_repetition
#print axioms repeatable_injective
#print axioms record_of_repetition
end Motion
