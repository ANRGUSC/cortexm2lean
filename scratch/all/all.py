"""All clean functions of notes/examples/late2 and late5: all.py OUT writes contracts and ELFs. Each is translated once."""
import importlib.util, pathlib, sys
D = pathlib.Path(__file__).resolve().parent
SETS = {'a': ('water_plan', 'lift_trip', 'knit_row', 'water_plan_wrong'), 'b': ('jam_shelf', 'tram_bell', 'kite_tail', 'soup_pot', 'sled_run', 'bead_cord', 'ctl_mushroom', 'ctl_postbox', 'jam_shelf_wrong', 'kite_tail_wrong'),
        'c': ('hive_round', 'ctl_parcel', 'ctl_chess', 'ctl_bus', 'hive_round_wrong')}
out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
for d, names in SETS.items():
    sp = importlib.util.spec_from_file_location('late_' + d, D / d / 'late.py'); m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
    for n in names:
        m.write(out, n)
        for p in m.TARGET: m.build(out, n, p)
