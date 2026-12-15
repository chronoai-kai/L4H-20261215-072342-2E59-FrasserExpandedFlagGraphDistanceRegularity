import Target

universe u v

def FrasserFano.incident (p b : Fin 7) : Prop := p = b ∨ p = b + 1 ∨ p = b + 3

instance (p b : Fin 7) : Decidable (FrasserFano.incident p b) :=
  inferInstanceAs (Decidable (p = b ∨ p = b + 1 ∨ p = b + 3))

theorem FrasserFano.unique_line :
    ∀ p q : Fin 7, p ≠ q → ∃! b : Fin 7, FrasserFano.incident p b ∧ FrasserFano.incident q b := by
  simp only [ExistsUnique]
  decide

theorem FrasserFano.line_size (b : Fin 7) :
    Nat.card {p : Fin 7 // FrasserFano.incident p b} = 3 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases b <;> decide

def FrasserFano.lifted (p : ULift.{u} (Fin 7)) (b : ULift.{v} (Fin 7)) : Prop :=
  FrasserFano.incident p.down b.down

theorem FrasserFano.lifted_unique {p : ULift.{u} (Fin 7)} {q : ULift.{u} (Fin 7)} (hne : p ≠ q) :
    ∃! b : ULift.{v} (Fin 7), FrasserFano.lifted p b ∧ FrasserFano.lifted q b := by
  have hdown : p.down ≠ q.down := fun h => hne (ULift.ext h)
  obtain ⟨b, hb, hu⟩ := FrasserFano.unique_line p.down q.down hdown
  exact ⟨ULift.up b, hb, fun y hy => ULift.ext (hu y.down hy)⟩

theorem FrasserFano.lifted_line_size (b : ULift.{v} (Fin 7)) :
    Nat.card {p : ULift.{u} (Fin 7) // FrasserFano.lifted p b} = 3 := by
  let e : {p : ULift.{u} (Fin 7) // FrasserFano.lifted p b} ≃
      {p : Fin 7 // FrasserFano.incident p b.down} :=
    ⟨fun p => ⟨p.val.down, p.property⟩, fun p => ⟨ULift.up p.val, p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, FrasserFano.line_size]

abbrev FrasserFano.Vertex :=
  FrasserExpandedFlagVertex FrasserFano.lifted.{u,v} 1

def FrasserFano.clone : FrasserFano.Vertex.{u,v} := Sum.inl (ULift.up 0, 0)

def FrasserFano.flag0 : FrasserFano.Vertex.{u,v} := Sum.inr ⟨(ULift.up 0, ULift.up 0), by
  exact Or.inl rfl⟩

def FrasserFano.flag1 : FrasserFano.Vertex.{u,v} := Sum.inr ⟨(ULift.up 1, ULift.up 0), by
  exact Or.inr (Or.inl rfl)⟩

def FrasserFano.flag3 : FrasserFano.Vertex.{u,v} := Sum.inr ⟨(ULift.up 3, ULift.up 0), by
  exact Or.inr (Or.inr rfl)⟩

abbrev FrasserFano.graph : SimpleGraph FrasserFano.Vertex.{u,v} :=
  frasserExpandedFlagGraph FrasserFano.lifted.{u,v} 1

theorem FrasserFano.no_common_neighbor :
    IsEmpty {z : FrasserFano.Vertex.{u,v} // FrasserFano.graph.dist FrasserFano.clone z = 1 ∧
      FrasserFano.graph.dist FrasserFano.flag0 z = 1} := by
  refine ⟨fun ⟨z, hx, hy⟩ => ?_⟩
  have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hx
  have hadj' := SimpleGraph.dist_eq_one_iff_adj.mp hy
  cases z with
  | inl v =>
    change ULift.up (0 : Fin 7) = v.1 ∧ (ULift.up (0 : Fin 7), (0 : Fin 1)) ≠ v at hadj
    exact hadj.2 (Prod.ext hadj.1 (Subsingleton.elim _ _))
  | inr f =>
    change ULift.up (0 : Fin 7) = f.val.1 at hadj
    change ULift.up (0 : Fin 7) = f.val.2 ∧
      (⟨(ULift.up 0, ULift.up 0), Or.inl rfl⟩ : FrasserFlag FrasserFano.lifted.{u,v}) ≠ f at hadj'
    exact hadj'.2 (Subtype.ext (Prod.ext hadj hadj'.1))

theorem wishpool_disproof : ¬ wishpool_target_prop.{u,v} := by
  intro h
  have hcard : Nat.card (ULift.{u} (Fin 7)) = Nat.card (ULift.{v} (Fin 7)) := by simp
  have hreg := h (ULift.{u} (Fin 7)) (ULift.{v} (Fin 7)) FrasserFano.lifted 1 3
    hcard (by decide) (fun {_ _} hne => FrasserFano.lifted_unique hne) FrasserFano.lifted_line_size (by decide)
  obtain ⟨_, counts, hc⟩ := hreg
  have hadd₁ : FrasserFano.graph.{u,v}.Adj FrasserFano.clone FrasserFano.flag0 := rfl
  have hadd₂ : FrasserFano.graph.{u,v}.Adj FrasserFano.flag0 FrasserFano.flag1 :=
    ⟨rfl, by intro h; have hh := congrArg (fun f => f.val.1.down) h; exact (by decide : (0 : Fin 7) ≠ 1) hh⟩
  have h₁ := hc FrasserFano.clone FrasserFano.flag0 1 1
  have h₂ := hc FrasserFano.flag0 FrasserFano.flag1 1 1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadd₁] at h₁
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadd₂] at h₂
  have hzero : Nat.card {z : FrasserFano.Vertex.{u,v} // FrasserFano.graph.dist FrasserFano.clone z = 1 ∧
      FrasserFano.graph.dist FrasserFano.flag0 z = 1} = 0 := by
    have := FrasserFano.no_common_neighbor.{u,v}
    exact Nat.card_of_isEmpty
  have hpos : 0 < Nat.card {z : FrasserFano.Vertex.{u,v} // FrasserFano.graph.dist FrasserFano.flag0 z = 1 ∧
      FrasserFano.graph.dist FrasserFano.flag1 z = 1} := by
    apply Nat.card_pos_iff.mpr
    refine ⟨⟨⟨FrasserFano.flag3, SimpleGraph.dist_eq_one_iff_adj.mpr ?_,
      SimpleGraph.dist_eq_one_iff_adj.mpr ?_⟩⟩, inferInstance⟩
    · exact ⟨rfl, by intro h; have hh := congrArg (fun f => f.val.1.down) h; exact (by decide : (0 : Fin 7) ≠ 3) hh⟩
    · exact ⟨rfl, by intro h; have hh := congrArg (fun f => f.val.1.down) h; exact (by decide : (1 : Fin 7) ≠ 3) hh⟩
  rw [h₂, ← h₁, hzero] at hpos
  exact (Nat.lt_irrefl _) hpos
