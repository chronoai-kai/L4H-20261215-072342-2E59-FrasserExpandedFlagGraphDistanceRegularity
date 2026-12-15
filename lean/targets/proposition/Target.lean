import Mathlib

universe u v w

abbrev FrasserFlag {P : Type u} {B : Type v} (I : P → B → Prop) :=
  {f : P × B // I f.1 f.2}

abbrev FrasserExpandedFlagVertex {P : Type u} {B : Type v} (I : P → B → Prop) (K : ℕ) :=
  (P × Fin K) ⊕ FrasserFlag I

abbrev frasserExpandedFlagAdj {P : Type u} {B : Type v} {I : P → B → Prop} {K : ℕ} :
    FrasserExpandedFlagVertex I K → FrasserExpandedFlagVertex I K → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
  | .inl x, .inr f => x.1 = f.val.1
  | .inr f, .inl x => x.1 = f.val.1
  | .inr f, .inr g => f.val.2 = g.val.2 ∧ f ≠ g

abbrev frasserExpandedFlagGraph {P : Type u} {B : Type v} (I : P → B → Prop) (K : ℕ) :
    SimpleGraph (FrasserExpandedFlagVertex I K) where
  Adj := frasserExpandedFlagAdj
  symm := ⟨by
    rintro (x | f) (y | g) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | f) h <;> exact h.2 rfl⟩

/-- Distance regularity of a finite simple graph via its intersection numbers. -/
def frasserIsDistanceRegular {V : Type w} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∃ intersectionNumbers : ℕ → ℕ → ℕ → ℕ,
      ∀ (x y : V) (i j : ℕ),
        Nat.card {z : V // G.dist x z = i ∧ G.dist y z = j} =
          intersectionNumbers i j (G.dist x y)

/-- The affirmative claim in Frasser, §6.4, fourth bullet. -/
def wishpool_target_prop : Prop :=
  ∀ (P : Type u) (B : Type v) (I : P → B → Prop) (K k : ℕ)
    [Fintype P] [Finite B] [Nonempty P],
    Nat.card P = Nat.card B →
    3 ≤ k →
    (∀ ⦃p q : P⦄, p ≠ q → ∃! b : B, I p b ∧ I q b) →
    (∀ b : B, Nat.card {p : P // I p b} = k) →
    0 < K →
    frasserIsDistanceRegular (frasserExpandedFlagGraph I K)
