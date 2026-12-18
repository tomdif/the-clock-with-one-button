import Alignment

/-! From the bare family of binary relations to a canonical ring.
The subgroup is defined without a base point, a chosen step, a coordinate
map, a numbering of the channels or recursive arithmetic laws. -/
noncomputable section
namespace Incidence
variable {S I : Type*}

/-- No nonempty proper union of orbits. The predicate uses sets,
a permutation and the family of relations, with no integer parameter. -/
def motion (E : I → S → S → Prop) (T : Equiv.Perm S) : Prop :=
  (∀ A : Set S, A.Nonempty → (∀ x, T x ∈ A ↔ x ∈ A) → A = Set.univ) ∧
  ∀ i a b, E i (T a) (T b) ↔ E i a b

theorem motion_iff {E : I → S → S → Prop} {T : Equiv.Perm S} :
    motion E T ↔ commonStep E T := by
  unfold motion commonStep
  apply and_congr_left'
  constructor
  · intro f x y
    let A : Set S := Set.range (fun n : ℤ => (T^n) x)
    have step (k : ℤ) : (T^(k+1)) x = T ((T^k) x) := by
      rw [add_comm k, zpow_add, zpow_one]
      rfl
    have all : A = Set.univ := by
      apply f A ⟨_,0,rfl⟩
      intro z
      constructor
      · rintro ⟨m,h⟩
        refine ⟨m-1,T.injective ?_⟩
        change T ((T^(m-1)) x) = T z
        rw [← step, sub_add_cancel]
        exact h
      · rintro ⟨m,rfl⟩
        exact ⟨m+1,step m⟩
    have hy : y ∈ A := all.symm ▸ Set.mem_univ y
    exact hy
  · intro f A ha stable
    obtain ⟨x,hx⟩ := ha
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨n,rfl⟩ := f x y
    have step (k : ℤ) : (T^(k+1)) x = T ((T^k) x) := by
      rw [add_comm k, zpow_add, zpow_one]
      rfl
    induction n using Int.inductionOn' (b := 0) with
    | zero => simpa using hx
    | succ k _ ih => rw [step, stable]; exact ih
    | pred k _ ih => rw [← stable, ← step, sub_add_cancel]; exact ih

def translations (E : I → S → S → Prop) : Subgroup (Equiv.Perm S) :=
  Subgroup.centralizer {T | motion E T}

variable {E : I → S → S → Prop} {p : I → Nat.Primes} {T : Equiv.Perm S}

theorem translationPower [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) (g : Equiv.Perm S) :
    g ∈ translations E ↔ ∃ n : ℤ, g = T^n := by
  rw [translations, Subgroup.mem_centralizer_iff]
  constructor
  · intro hg
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨n,hn⟩ := h.1 x (g x)
    refine ⟨n,?_⟩
    have comm : Commute T g := hg T (motion_iff.mpr h)
    ext y
    obtain ⟨k,rfl⟩ := h.1 x y
    rw [← Equiv.Perm.mul_apply, ← (comm.zpow_left k).eq, Equiv.Perm.mul_apply,
      ← hn, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_add, add_comm k n]
  · rintro ⟨n,rfl⟩ U hu
    rcases exactlyTwo loc all h (motion_iff.mp hu) with hU|hU <;> subst U
    · exact ((Commute.refl T).zpow_right n).eq
    · exact (((Commute.refl T).inv_left).zpow_right n).eq

abbrev ShiftGroup (E : I → S → S → Prop) := Additive (translations E)

def coord [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) : ℤ ≃+ ShiftGroup E := by
  let f : ℤ → ShiftGroup E := fun n =>
    Additive.ofMul ⟨T^n, (translationPower loc all h _).mpr ⟨n,rfl⟩⟩
  have inj : Function.Injective f := by
    intro a b he
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    have eq : T^a = T^b := congrArg (fun u : ShiftGroup E => u.toMul.val) he
    exact (orbitBijective T h.1 x).1 (congrArg (fun g : Equiv.Perm S => g x) eq)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨n,hn⟩ := (translationPower loc all h _).mp u.toMul.property
    exact ⟨n,congrArg Additive.ofMul (show (f n).toMul = u.toMul by
      apply Subtype.ext
      exact hn.symm)⟩
  refine { Equiv.ofBijective f ⟨inj,onto⟩ with map_add' := ?_ }
  intro a b
  change f (a+b) = f a + f b
  apply Additive.toMul.injective
  apply Subtype.ext
  exact zpow_add T a b

theorem abelian [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (h : commonStep E T) : ∀ x y : ShiftGroup E, x + y = y + x := by
  let e := coord loc all h
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  rw [← map_add,← map_add,add_comm a b]

abbrev abelianGroup (comm : ∀ x y : ShiftGroup E, x+y = y+x) : AddCommGroup (ShiftGroup E) :=
  { (inferInstance : AddGroup (ShiftGroup E)) with add_comm := comm }

/-- On an infinite cyclic group the *canonical* unital ring map is a bijection.
The chosen group coordinate occurs only in the proof of bijectivity. -/
theorem endomorphisms {G : Type*} [AddCommGroup G] (e : ℤ ≃+ G) :
    Function.Bijective (Int.castRingHom (AddMonoid.End G)) := by
  have mul (i j : ℤ) : i • j = i*j := by simp
  have pow (a b : ℤ) : (Int.castRingHom (AddMonoid.End G) a) (e b) = e (a*b) := by
    change (a : AddMonoid.End G) (e b) = _
    rw [AddMonoid.End.intCast_apply, ← map_zsmul, mul]
  constructor
  · intro a b h
    have v := congrArg (fun f : AddMonoid.End G => f (e 1)) h
    change (Int.castRingHom (AddMonoid.End G) a) (e 1) =
      (Int.castRingHom (AddMonoid.End G) b) (e 1) at v
    rw [pow,pow,mul_one,mul_one] at v
    exact e.injective v
  · intro f
    obtain ⟨a,ha⟩ := e.surjective (f (e 1))
    refine ⟨a,?_⟩
    ext x
    obtain ⟨b,rfl⟩ := e.surjective x
    rw [pow, mul_comm a b, ← mul b a, map_zsmul, ha, ← map_zsmul, ← map_zsmul,
      mul,mul_one]

def CanonicalRing (G : Type*) [AddCommGroup G] : Prop :=
  Function.Bijective (Int.castRingHom (AddMonoid.End G))

theorem ringFromRelations [Infinite S] (loc : localClasses E p) (all : Function.Surjective p)
    (existsStep : ∃ T, motion E T) :
    ∃ comm : ∀ x y : ShiftGroup E, x+y = y+x,
      @CanonicalRing (ShiftGroup E) (abelianGroup comm) := by
  obtain ⟨T,hm⟩ := existsStep
  have h := motion_iff.mp hm
  refine ⟨abelian loc all h, ?_⟩
  exact @endomorphisms (ShiftGroup E) (abelianGroup (abelian loc all h)) (coord loc all h)

/-- Every unital isomorphism from the integers agrees with this one. -/
theorem uniqueRing {G : Type*} [AddCommGroup G] (h : CanonicalRing G) :
    ∃! f : ℤ ≃+* AddMonoid.End G, ∀ k : ℤ, ∀ x : G, f k x = k • x := by
  let e := RingEquiv.ofBijective (Int.castRingHom (AddMonoid.End G)) h
  refine ⟨e, fun k x => ?_, fun g _ => ?_⟩
  · exact AddMonoid.End.intCast_apply k x
  · apply RingEquiv.ext
    intro i
    simpa only [Int.cast_id] using (map_intCast g i).trans (map_intCast e i).symm

end Incidence
#print axioms Incidence.uniqueRing
#print axioms Incidence.motion_iff
#print axioms Incidence.translationPower
#print axioms Incidence.coord
#print axioms Incidence.endomorphisms
#print axioms Incidence.ringFromRelations
