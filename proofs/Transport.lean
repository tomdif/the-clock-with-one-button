import Extend

/-! Completing a dense record with stationary distances creates a continuous
commutative operation, with neutral element and continuous subtraction. -/
noncomputable section
open Set Metric
namespace Motion

variable {X : Type*} [MetricSpace X]

structure Table (X : Type*) [MetricSpace X] where
  o : X
  plus : X → X → X
  minus : X → X → X
  jp : Joint plus
  jm : Joint minus
  neutral : ∀ x, plus o x = x
  symm : ∀ x y, plus x y = plus y x
  undo : ∀ x y, plus (minus x y) y = x
  assoc : ∀ x y z, plus (plus x y) z = plus x (plus y z)
  same : ∀ x y z, dist (plus x z) (plus y z) = dist x y

theorem finish_table [CompleteSpace X] {A : Type*} [AddCommGroup A] (p : A → X)
    (dense : DenseRange p) (d : ∀ i j k, dist (p (i+k)) (p (j+k)) = dist (p i) (p j)) :
    ∃ T : Table X, T.o = p 0 ∧ ∀ i j, T.plus (p i) (p j) = p (i+j) := by
  have plus (i j k l : A) :
      dist (p (i+j)) (p (k+l)) ≤ dist (p i) (p k) + dist (p j) (p l) := by
    apply (dist_triangle _ (p (k+j)) _).trans
    rw [d,add_comm k j,add_comm k l,d]
  have minus (i j k l : A) :
      dist (p (i-j)) (p (k-l)) ≤ dist (p i) (p k) + dist (p j) (p l) := by
    have neg : dist (p (-j)) (p (-l)) = dist (p j) (p l) := by
      rw [← d _ _ (j+l),neg_add_cancel_left,add_comm j l,neg_add_cancel_left,dist_comm]
    rw [sub_eq_add_neg,sub_eq_add_neg,← neg]
    exact plus _ _ _ _
  obtain ⟨f,jf,add⟩ := extend_table dense (fun i j => p (i+j)) plus
  obtain ⟨g,jg,sub⟩ := extend_table dense (fun i j => p (i-j)) minus
  have n (x : X) : f (p 0) x = x := by
    refine dense.induction_on x ?_ ?_
    · exact isClosed_eq (jf.subst continuous_const continuous_id) continuous_id
    intro i
    rw [add,zero_add]
  have s (x y : X) : f x y = f y x := by
    refine dense.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (jf.subst continuous_fst continuous_snd) (jf.subst continuous_snd continuous_fst)
    intro i j
    rw [add,add,add_comm]
  have u (x y : X) : f (g x y) y = x := by
    refine dense.induction_on₂ ?_ ?_ x y
    · exact isClosed_eq (jf.subst (jg.subst continuous_fst continuous_snd) continuous_snd) continuous_fst
    intro i j
    rw [sub,add,sub_add_cancel]
  have a (x y z : X) : f (f x y) z = f x (f y z) := by
    refine dense.induction_on₃ ?_ ?_ x y z
    · exact isClosed_eq
        (jf.subst (jf.subst continuous_fst continuous_snd.fst) continuous_snd.snd)
        (jf.subst continuous_fst (jf.subst continuous_snd.fst continuous_snd.snd))
    intro i j k
    rw [add,add,add,add,add_assoc]
  have m (x y z : X) : dist (f x z) (f y z) = dist x y := by
    refine dense.induction_on₃ ?_ ?_ x y z
    · exact isClosed_eq
        ((jf.subst continuous_fst continuous_snd.snd).dist
          (jf.subst continuous_snd.fst continuous_snd.snd))
        (continuous_fst.dist continuous_snd.fst)
    intro i j k
    rw [add,add,d]
  exact ⟨⟨p 0,f,g,jf,jg,n,s,u,a,m⟩,rfl,add⟩

#print axioms finish_table
end Motion
