# What Must an Instrument Remember? Exact Historical Inference from a Finite Record
# Foundations of Science • Online Resource 1
# Scott Allen Cave
# Matsqui Territory — Abbotsford, British Columbia, Canada
# Scott@rook.ca

from itertools import product

def exchange(initial, colour, value):
    if value == initial:
        return colour
    if value == colour:
        return initial
    return value

def feasible_table(table, states, labels, motion=(1, 2, 0)):
    # Explore each start until the finite pair (position, memory) repeats.
    seen_answers = {}
    for start in range(len(motion)):
        x, memory = start, 0
        visited = set()
        while (x, memory) not in visited:
            visited.add((x, memory))
            for z, allowed in enumerate(labels):
                if start in allowed:
                    key = (x, memory, z)
                    if seen_answers.setdefault(key, start) != start:
                        return False
            memory = table[states*x + memory]
            x = motion[x]
    return True

def component_check():
    """Compare the component formula with recorder search on every three-state map."""
    positions = range(3)
    pairs = ((0, 1), (0, 2), (1, 2))
    total, savings = 0, 0

    def colour_with_fewest_states(edges):
        for size in range(1, 4):
            for colours in product(range(size), repeat=3):
                if all(colours[a] != colours[b] for a, b in edges):
                    return size, colours
        raise AssertionError('three colours always suffice')

    for motion in product(positions, repeat=3):
        reachable = []
        for start in positions:
            path = set()
            current = start
            while current not in path:
                path.add(current)
                current = motion[current]
            reachable.append(path)
        for flags in product((False, True), repeat=len(pairs)):
            edges = [pair for pair, present in zip(pairs, flags) if present]
            # Private singleton labels ensure that every start has an attainable run.
            labels = [(s,) for s in positions] + edges
            within = [(a, b) for a, b in edges if reachable[a] & reachable[b]]
            size, colours = colour_with_fewest_states(within)
            table = [exchange(0, colours[motion[x]], exchange(0, colours[x], m))
                     for x in positions for m in range(size)]
            assert feasible_table(table, size, labels, motion)
            for smaller in range(1, size):
                assert not any(feasible_table(trial, smaller, labels, motion)
                               for trial in product(range(smaller), repeat=3 * smaller))
            savings += size < colour_with_fewest_states(edges)[0]
            total += 1
    assert total == 216
    return {'maps': 27, 'graphs': 8, 'cases': total,
            'strict_improvements_over_global_colouring': savings}


if __name__ == '__main__':
    print(component_check())
